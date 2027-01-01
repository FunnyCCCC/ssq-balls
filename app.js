'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const DATA = 'data/';

  const BG = [7, 9, 13];
  const DIM = [55, 65, 80];

  let meta, drawn, drawnByQi, zhushu, feats, coords, combos, offsets, combosP = null;
  let N = 0, TOTAL = 0;
  let X0 = 0, Y0 = 0, X1 = 0, Y1 = 0;
  let cv, ctx, ov, octx, dpr = 1;
  let scale = 1, ox = 0, oy = 0, fitScale = 1;
  let sel = -1;
  let yearIdx;                    // Int8Array(-1 未开出 / 0..23 年份)
  let ringOfZhu = null;
  const PAL = [];                 // 24 个年份色
  const PAL_CSS = [];
  const PAL_U32 = [];
  let DIM_U32 = 0, BG_U32 = 0;
  // 已选红球组合 → 它来自哪个球（形式序号 i）。
  // 用 Map 而不是 Set：记住「这一注是从哪个球勾的」，已选清单才能按球分组、一键回到那个球。
  const picked = new Map();
  const pointers = new Map();
  let drag = null, pinch = null, raf = 0, rafFull = 0, wheelTimer = 0;

  // 预渲染的整幅球阵位图（1 数据像素 = 1 位图像素），任何视图 = 一次 drawImage。
  // 两张：
  //  bmpFull —— 不缩小时用，灰球和彩球都是 3×3（= 直径 3 数据像素，和矢量球的
  //              直径 2×1.5×scale 完全一致，保证位图↔矢量切换时球不大不小）；
  //  bmpLow  —— 缩到总览（scale<0.9）时用，彩球加粗到 5×5，否则 1% 的彩点
  //              （3494/338989）被双线性插值糊得看不见。
  const bmpFull = document.createElement('canvas');
  const bmpLow = document.createElement('canvas');
  let bmpReady = false;

  const VEC_MIN = 5;              // scale 超过此值改走矢量精绘
  let SNAP_CSS = 4;               // 放大后彩点的「吸附」半径（css px），见 pick()
  let wheelFast = false;

  // ---------- 颜色 ----------
  function hsv2rgb(h, s, v) {
    const i = Math.floor(h * 6), f = h * 6 - i;
    const p = v * (1 - s), q = v * (1 - f * s), t = v * (1 - (1 - f) * s);
    switch (i % 6) {
      case 0: return [v, t, p];
      case 1: return [q, v, p];
      case 2: return [p, v, t];
      case 3: return [p, q, v];
      case 4: return [t, p, v];
      default: return [v, p, q];
    }
  }
  for (let i = 0; i < 24; i++) {
    const c = hsv2rgb((0.02 + 0.80 * i / 23) % 1, 0.72, 1.0).map(x => Math.round(x * 255));
    PAL.push(c);
    PAL_CSS.push(`rgb(${c[0]},${c[1]},${c[2]})`);
    PAL_U32.push((255 << 24) | (c[2] << 16) | (c[1] << 8) | c[0]);   // little-endian ABGR
  }
  DIM_U32 = (255 << 24) | (DIM[2] << 16) | (DIM[1] << 8) | DIM[0];
  BG_U32 = (255 << 24) | (BG[2] << 16) | (BG[1] << 8) | BG[0];

  const pad2 = n => (n < 10 ? '0' + n : '' + n);

  // ---------- 加载 ----------
  async function boot() {
    const [m, dr] = await Promise.all([
      fetch(DATA + 'meta.json').then(r => r.json()),
      fetch(DATA + 'drawn.json').then(r => r.json()),
    ]);
    meta = m; drawn = dr;
    N = meta.N; TOTAL = meta.total;
    X0 = meta.x0; Y0 = meta.y0; X1 = meta.x1; Y1 = meta.y1;

    const [zb, fb, xb] = await Promise.all([
      fetch(DATA + 'zhushu.bin').then(r => r.arrayBuffer()),
      fetch(DATA + 'feats.bin').then(r => r.arrayBuffer()),
      fetch(DATA + 'coords.bin').then(r => r.arrayBuffer()),
    ]);
    zhushu = new Uint8Array(zb);
    feats = new Uint8Array(fb);
    coords = new Uint16Array(xb);
    // combos.bin 最大（6.6MB，压缩后约 3MB），而只有「点开某颗球列出全部注数」时才用得到。
    // 所以不让它卡住首屏：后台先开始下载，球阵照常先画出来；点球时如果还没到就等它。
    // 慢网下（比如国内访问 github.io）这一条能把首屏时间从 4 分钟缩到几十秒。
    combosP = fetch(DATA + 'combos.bin').then(r => r.arrayBuffer()).then(cb => {
      combos = new Uint8Array(cb);
    }).catch(() => {});

    offsets = new Int32Array(N + 1);
    let acc = 0;
    for (let i = 0; i < N; i++) { offsets[i] = acc; acc += zhushu[i]; }
    offsets[N] = acc;

    yearIdx = new Int8Array(N).fill(-1);
    drawnByQi = new Map();
    for (const k in drawn) {
      const i = +k, recs = drawn[k];
      let y = 0;
      for (const r of recs) { if (r[1] > y) y = r[1]; drawnByQi.set(r[0], i); }
      yearIdx[i] = Math.max(0, Math.min(23, y - 2003));
    }
    const zvals = [...new Set(zhushu)].sort((a, b) => b - a);
    ringOfZhu = new Map(zvals.map((v, k) => [v, k + 1]));

    buildGrid();

    cv = $('cv');
    ctx = cv.getContext('2d', { alpha: false });
    ov = $('ov');
    octx = ov.getContext('2d');
    buildBitmaps();
    sizeCanvas();
    new ResizeObserver(() => { if (sizeCanvas()) render(false); }).observe($('left'));
    initFilter();
    bindEvents();
    fit();
    loadPicked();
    updateCart();
  }

  // 整幅球阵一次性渲染成位图（1883×1883），之后任何缩放平移都只是 drawImage。
  const DOTR = 1;                 // 精细位图：3×3（灰球彩球一样大）
  const DOTR_HI = 2;              // 总览位图里的彩球：5×5
  const LOW_DIV = 2;              // 总览位图（scale<0.9 才用）按 1/2 分辨率存，省 3/4 显存
  // 一张一张建：位图 ImageData 各 14MB，同时存在会让内嵌 WebView 内存吃紧
  // （load 阶段偶发白屏/无响应），所以建完一张再建下一张，中间不保留临时缓冲。
  function buildBitmaps() {
    const W0 = X1 - X0 + 2, H0 = Y1 - Y0 + 2;
    // 圆点掩模：像素覆盖率 cov = clamp(rr + 0.75 − 到球心的距离, 0, 1)，
    // 边缘像素按 cov 与底色混出抗锯齿的灰阶 → 放大看球是圆的（以前是 3×3 的方块）。
    const LVC = 16;                        // 覆盖率量化级数
    const disc = rr => {
      const m = [];
      for (let dy = -rr; dy <= rr; dy++) {
        for (let dx = -rr; dx <= rr; dx++) {
          const cov = Math.min(1, Math.max(0, rr + 0.75 - Math.hypot(dx, dy)));
          if (cov > 0.15) m.push(dx, dy, Math.round(cov * LVC));
        }
      }
      return m;
    };
    const M_DOT = disc(DOTR), M_HI = disc(DOTR_HI);
    const mkTab = c => {
      const t = new Uint32Array(LVC + 1);
      for (let k = 0; k <= LVC; k++) {
        const w = k / LVC;
        t[k] = (255 << 24) |
          (Math.round(BG[2] + (c[2] - BG[2]) * w) << 16) |
          (Math.round(BG[1] + (c[1] - BG[1]) * w) << 8) |
          Math.round(BG[0] + (c[0] - BG[0]) * w);
      }
      return t;
    };
    const TAB_DIM = mkTab(DIM), TAB_PAL = PAL.map(mkTab);
    const paintOne = (cvEl, div, hiDots) => {
      const w = Math.ceil(W0 / div), h = Math.ceil(H0 / div);
      cvEl.width = w; cvEl.height = h;
      const c2 = cvEl.getContext('2d', { alpha: false });
      const im = c2.createImageData(w, h);
      const u32 = new Uint32Array(im.data.buffer);
      u32.fill(BG_U32);
      // 按掩模盖章：mask 里每 3 个数是 (dx, dy, 覆盖率级)，tab 是该颜色按覆盖率的混色表
      const paint = (x, y, tab, mask) => {
        for (let k = 0; k < mask.length; k += 3) {
          const yy = y + mask[k + 1];
          if (yy < 0 || yy >= h) continue;
          const xx = x + mask[k];
          if (xx < 0 || xx >= w) continue;
          u32[yy * w + xx] = tab[mask[k + 2]];
        }
      };
      const bx = i => Math.round((coords[i * 2] - X0) / div);
      const by = i => Math.round((coords[i * 2 + 1] - Y0) / div);
      // 先铺全部（灰），再把开出的按年份色盖上去，保证彩点不被邻球灰点吃掉
      for (let i = 0; i < N; i++) paint(bx(i), by(i), TAB_DIM, M_DOT);
      for (let i = 0; i < N; i++) {
        const yi = yearIdx[i];
        if (yi < 0) continue;
        paint(bx(i), by(i), TAB_PAL[yi], hiDots ? M_HI : M_DOT);
      }
      c2.putImageData(im, 0, 0);
    };
    paintOne(bmpFull, 1, false);
    paintOne(bmpLow, LOW_DIV, true);
    bmpReady = true;
  }

  function sizeCanvas() {
    const r = cv.getBoundingClientRect();
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    // 限制后端像素 ≤ 1600×1600 等效面积，防止大 canvas 在内嵌 WebView 合成卡顿
    let w = Math.max(200, Math.round(r.width * dpr));
    let h = Math.max(200, Math.round(r.height * dpr));
    const MAXPX = 1600 * 1600;
    if (w * h > MAXPX) {
      const k = Math.sqrt(MAXPX / (w * h));
      w = Math.round(w * k); h = Math.round(h * k);
    }
    if (cv.width === w && cv.height === h) return false;
    cv.width = w; cv.height = h;
    ov.width = w; ov.height = h;
    return true;
  }

  function fit() {
    const w = cv.width, h = cv.height;
    scale = Math.min(w / (X1 - X0 + 1), h / (Y1 - Y0 + 1)) * 0.94;
    ox = (w - (X1 - X0) * scale) / 2 - X0 * scale;
    oy = (h - (Y1 - Y0) * scale) / 2 - Y0 * scale;
    fitScale = scale;
    render(false);
  }

  // ---------- 绘制 ----------
  // 手势中/手势结束画的东西必须完全一致：以前 fast 路径一律走位图、结束才切矢量，
  // 而位图里的球（3×3 数据像素）比矢量球大一圈 →「按住拖时球变大、松手又缩回去」。
  function requestFast() {           // 手势中：每帧一次
    if (raf) return;
    raf = requestAnimationFrame(() => { raf = 0; render(); });
  }
  function requestFull() {           // 手势结束 / 缩放结束：补画一帧
    if (rafFull) return;
    rafFull = requestAnimationFrame(() => { rafFull = 0; render(); });
  }

  function render() {
    if (!bmpReady) return;
    const w = cv.width, h = cv.height;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.fillStyle = `rgb(${BG[0]},${BG[1]},${BG[2]})`;
    ctx.fillRect(0, 0, w, h);
    if (scale > VEC_MIN) {
      // 矢量精绘：深度放大时可见球很少，拖动时也用它，球大小同一套参数
      ctx.imageSmoothingEnabled = false;
      collectVisible(w, h);
      paintVector(w, h);
    } else {
      // 位图路径：把「位图像素→屏幕像素」写进变换矩阵，再整幅 drawImage。
      // 不用 9 参数 drawImage 的源矩形——复位/缩小视图时源矩形会越出位图
      // 边界，WebKit 对越界源矩形会直接画空（整屏黑）。
      const bmp = scale < 0.9 ? bmpLow : bmpFull;
      const div = scale < 0.9 ? LOW_DIV : 1;      // bmpLow 是 1/2 分辨率存的
      ctx.imageSmoothingEnabled = scale < 1;
      // 屏幕坐标 = (数据坐标 + 0)*scale + ox；位图像素 b = (数据坐标 − X0)/div，
      // 所以 屏幕 = b*(scale*div) + (ox + X0*scale)，平移量必须 +X0*scale（不是 −）。
      ctx.setTransform(scale * div, 0, 0, scale * div, ox + X0 * scale, oy + Y0 * scale);
      ctx.drawImage(bmp, 0, 0);
      ctx.setTransform(1, 0, 0, 1, 0, 0);
    }
    drawSel();
  }

  // 深度放大时用矢量重画可见球（单次遍历 + 已开出的按年小批量分组）
  function paintVector(w, h) {
    // 深度放大：空间网格，只遍历可见格子里的球。
    // r = 1.5*scale → 直径 3*scale，和位图里 3×3 的球点严格同尺寸（切换不跳变）
    // 半径上限写 8*dpr（设备像素），dpr=2/3 都是 8 css px 半径；
    // 原来写死 12 设备像素，在 dpr=3 的手机上只有 4 css px，彩点小得手指点不中。
    const r = Math.max(1.5, Math.min(8 * dpr, scale * 1.5));
    const vis = [];
    ctx.fillStyle = `rgb(${DIM[0]},${DIM[1]},${DIM[2]})`;
    ctx.beginPath();
    for (let p = 0, n = visibleList.length; p < n; p++) {
      const i = visibleList[p];
      const sx = coords[i * 2] * scale + ox, sy = coords[i * 2 + 1] * scale + oy;
      const yi = yearIdx[i];
      // 灰球也画圆：以前用 ctx.rect 画成方块，放大后看到的是正方形，和彩球的圆不一致
      if (yi < 0) { ctx.moveTo(sx + r, sy); ctx.arc(sx, sy, r, 0, 6.2832); }
      else vis.push(yi, sx, sy);
    }
    ctx.fill();
    for (let y = 0; y < 24; y++) {
      let any = false;
      for (let p = 0; p < vis.length; p += 3) {
        if (vis[p] !== y) continue;
        if (!any) { ctx.fillStyle = PAL_CSS[y]; ctx.beginPath(); any = true; }
        ctx.moveTo(vis[p + 1] + r, vis[p + 2]);
        ctx.arc(vis[p + 1], vis[p + 2], r, 0, 6.2832);
      }
      if (any) ctx.fill();
    }
  }

  // 可见性网格：CELL×CELL 数据像素一个格子
  const CELL = 40;
  let gw = 0, gh = 0, gridStart = null, gridIdx = null, visibleList = [];
  function buildGrid() {
    gw = Math.floor((X1 - X0) / CELL) + 2;
    gh = Math.floor((Y1 - Y0) / CELL) + 2;
    const buckets = new Array(gw * gh);
    for (let k = 0; k < buckets.length; k++) buckets[k] = [];
    for (let i = 0; i < N; i++) {
      let gx = Math.floor((coords[i * 2] - X0) / CELL);
      let gy = Math.floor((coords[i * 2 + 1] - Y0) / CELL);
      if (gx < 0) gx = 0; if (gy < 0) gy = 0;
      if (gx >= gw) gx = gw - 1; if (gy >= gh) gy = gh - 1;
      buckets[gy * gw + gx].push(i);
    }
    gridStart = new Int32Array(gw * gh + 1);
    let acc = 0;
    for (let k = 0; k < buckets.length; k++) { gridStart[k] = acc; acc += buckets[k].length; }
    gridStart[buckets.length] = acc;
    gridIdx = new Int32Array(acc);
    acc = 0;
    for (let k = 0; k < buckets.length; k++) {
      for (const i of buckets[k]) gridIdx[acc++] = i;
    }
  }

  function collectVisible(w, h) {
    // 视口对应的数据包围盒 → 覆盖到的格子 → 球索引列表
    const gx0 = Math.max(0, Math.floor((0 - ox) / scale - X0) / CELL | 0) - 1;
    const gy0 = Math.max(0, Math.floor((0 - oy) / scale - Y0) / CELL | 0) - 1;
    const gx1 = Math.min(gw - 1, (Math.floor((w - ox) / scale - X0) / CELL | 0) + 1);
    const gy1 = Math.min(gh - 1, (Math.floor((h - oy) / scale - Y0) / CELL | 0) + 1);
    visibleList.length = 0;
    if (gx1 < gx0 || gy1 < gy0) return;
    for (let gy = gy0; gy <= gy1; gy++) {
      const row = gy * gw;
      for (let gx = gx0; gx <= gx1; gx++) {
        const s = gridStart[row + gx], e = gridStart[row + gx + 1];
        for (let p = s; p < e; p++) visibleList.push(gridIdx[p]);
      }
    }
  }

  // 选中环画在独立的覆盖层画布上：不污染底图像素。
  // （合在一张画布时，白环+蓝环的颜色会被 pixelRatio 误判：蓝环 #60a5fa 离某个蓝色年份色只差 0.021 倍，
  //  白环是纯中性色 → 点到环上就判成「灰点」，于是显示「从未开出」，跟看到的彩点矛盾。）
  function drawSel() {
    if (!octx) return;
    octx.setTransform(1, 0, 0, 1, 0, 0);
    octx.clearRect(0, 0, ov.width, ov.height);
    // 已选来源球：琥珀色小环（和购物栏里的数字同色），一眼看出「哪些球里有勾过的注」，
    // 不用记住当初点了哪个球。画在覆盖层，不影响命中判定（pick() 不读 ov）。
    if (picked.size) {
      const seen = new Set();
      const rr = Math.max(7 * dpr, Math.min(18 * dpr, scale * 1.6));
      octx.strokeStyle = '#fbbf24';
      octx.lineWidth = Math.max(1.5, dpr * 0.9);
      octx.beginPath();
      for (const i of picked.values()) {
        if (seen.has(i)) continue;
        seen.add(i);
        const x = coords[i * 2] * scale + ox, y = coords[i * 2 + 1] * scale + oy;
        if (x < -rr || x > ov.width + rr || y < -rr || y > ov.height + rr) continue;
        octx.moveTo(x + rr, y);
        octx.arc(x, y, rr, 0, 6.2832);
      }
      octx.stroke();
    }
    // 指标筛选命中的球：青色细环（命中多于 6000 个就不逐个画了，只在上面的计数里看）
    if (fHits && fHits.length && fHits.length <= F_HL_MAX) {
      const fr = Math.max(5 * dpr, Math.min(13 * dpr, scale * 1.6));
      octx.strokeStyle = 'rgba(56,189,248,.92)';
      octx.lineWidth = Math.max(1.1, dpr * 0.75);
      octx.beginPath();
      for (const i of fHits) {
        const fx = coords[i * 2] * scale + ox, fy = coords[i * 2 + 1] * scale + oy;
        if (fx < -fr || fx > ov.width + fr || fy < -fr || fy > ov.height + fr) continue;
        octx.moveTo(fx + fr, fy);
        octx.arc(fx, fy, fr, 0, 6.2832);
      }
      octx.stroke();
    }
    if (sel < 0) return;
    const sx = coords[sel * 2] * scale + ox, sy = coords[sel * 2 + 1] * scale + oy;
    if (sx < -60 || sx > cv.width + 60 || sy < -60 || sy > cv.height + 60) return;
    const r = Math.max(10, Math.min(46, scale * 1.6));
    octx.imageSmoothingEnabled = true;
    octx.strokeStyle = '#ffffff';
    octx.lineWidth = Math.max(2, dpr);
    octx.beginPath(); octx.arc(sx, sy, r, 0, 6.2832); octx.stroke();
    octx.strokeStyle = '#60a5fa';
    octx.lineWidth = Math.max(1.5, dpr * 0.8);
    octx.beginPath(); octx.arc(sx, sy, r + 3.5, 0, 6.2832); octx.stroke();
  }

  // ---------- 命中测试 ----------
  // 选「你手指按住的那颗球」：先看哪些球的色块真的盖住了指尖位置——
  //   画面上灰球是 3×3 数据像素的方块、开出的彩球是 3×3（总览时 5×5）、矢量下是半径 1.5*scale 的圆。
  // 有彩块盖住指尖就选它（彩球是盖在灰球上面画的，看到什么就选什么），否则选盖住指尖的灰球，
  // 都没有才退回「阈值内最近的一颗」。
  // 为什么必须这么做：总览时一个屏幕像素压着几十上百个形式（最外环 15 万个球挤在一条
  // 5655 数据像素的环上，沿环相邻球只差 0.04 数据像素），只按「中心点距离最近」选球，
  // 会选到彩块底下/旁边的灰球，面板就显示「从未开出」，跟眼睛看到的颜色对不上。
  // 指尖下这个像素更像「年份色（彩点）」还是「中性色（背景 / 灰球 / 白色选中环）」？
  // 中性色只有 3 种（BG、DIM、白），彩点是 24 个高饱和年份色，用「离最近彩色的距离 /
  // 离最近中性色的距离」这个比值判：纯彩点≈0~1，纯中性≈几千，缩小时双线性混出来的暗边
  // 约 3 倍（例：rgb(117,98,39) 比灰球近 3.04 倍）→ 阈值取 4 把这类暗边也归到彩点一侧。
  function pixelRatio(cx, cy) {
    const x = Math.max(0, Math.min(cv.width - 1, Math.round(cx)));
    const y = Math.max(0, Math.min(cv.height - 1, Math.round(cy)));
    let p;
    try { p = ctx.getImageData(x, y, 1, 1).data; } catch (e) { return 0; }
    const R = p[0], G = p[1], B = p[2];
    const dn = c => (R - c[0]) * (R - c[0]) + (G - c[1]) * (G - c[1]) + (B - c[2]) * (B - c[2]);
    const bestN = Math.min(dn(BG), dn(DIM), dn([255, 255, 255]));
    let bestP = Infinity;
    for (let k = 0; k < 24; k++) { const dd = dn(PAL[k]); if (dd < bestP) bestP = dd; }
    return bestP / Math.max(bestN, 1);
  }

  function pick(cssX, cssY) {
    const px = cssX * dpr, py = cssY * dpr;
    const thr = Math.max(16 * dpr, 12);
    const t2 = thr * thr;
    const vec = scale > VEC_MIN;
    // 矢量球半径（设备像素）与 paintVector 的 r 完全一致：r = min(8*dpr, scale*1.5)
    const vr = Math.min(8 * dpr, scale * 1.5);
    const hD = vec ? vr + 1 : ((scale < 0.9 ? DOTR_HI * LOW_DIV : DOTR) * scale + 1);   // 彩块半宽 + 抗锯齿
    const hG = vec ? vr + 1 : (DOTR * scale + 1);                             // 灰块半宽
    // 放大后给彩点一层「吸附」：指尖落在彩点外 SNAP_CSS 个 css px 内也算点中它。
    // 手指的落点误差常有 5~10 css px，而放大后彩点本身只有 4~8 css px 半径，
    // 不加吸附就会点在彩点边缘外一点点 → 判成灰球 → 面板显示「从未开出」。
    // 缩小时 scale*0.5 很小，不会影响总览里「点到哪颗算哪颗」。
    // 放大（矢量）时给足 SNAP_CSS；刚越过位图/矢量分界的 scale≈VEC_MIN 给一部分；
    // 总览（scale≈0.39）时几乎为 0 → 总览仍严格「点到哪颗算哪颗」。
    const snap = SNAP_CSS * dpr * Math.min(1, scale / VEC_MIN);
    const hS = hD + snap;
    let bd = Infinity, best = -1;
    let bdD = Infinity, bdG = Infinity, bestD = -1, bestG = -1;
    let cd = Infinity, covD = -1;      // 盖住指尖的彩球（最近）
    let cg = Infinity, covG = -1;      // 盖住指尖的灰球（最近）
    let cdS = Infinity, snapD = -1;    // 指尖在吸附范围内（未真正压上）的彩球
    for (let i = 0; i < N; i++) {
      const dx = coords[i * 2] * scale + ox - px;
      const dy = coords[i * 2 + 1] * scale + oy - py;
      const ax = dx < 0 ? -dx : dx, ay = dy < 0 ? -dy : dy;
      const d2 = dx * dx + dy * dy;
      if (d2 < bd) { bd = d2; best = i; }
      if (d2 < t2) {
        if (yearIdx[i] >= 0) {
          if (d2 < bdD) { bdD = d2; bestD = i; }
          if (ax <= hD && ay <= hD && d2 < cd) { cd = d2; covD = i; }
          if (ax <= hS && ay <= hS && d2 < cdS) { cdS = d2; snapD = i; }
        } else {
          if (d2 < bdG) { bdG = d2; bestG = i; }
          if (ax <= hG && ay <= hG && d2 < cg) { cg = d2; covG = i; }
        }
      }
    }
    // 看到什么颜色就选什么球：彩点 → 最近的「开出过」的球（优先色块真盖住指尖的那颗）；
    // 灰点 → 最近的「未开出」球。判不出来（阈值内没有同类球）就退回最近的一颗。
    // 放大后：指尖只要落在彩点吸附范围内（彩点半径 + snap）就选它，宁可偏彩不偏灰
    // —— 因为高倍下灰点密密麻麻挤成一圈灰带，用户想点的只能是那个突出的彩点。
    let ch = -1;
    if (pixelRatio(px, py) < 4) ch = covD >= 0 ? covD : bestD;
    else ch = snapD >= 0 ? snapD : (covG >= 0 ? covG : bestG);
    if (ch < 0) ch = (best >= 0 && bd <= t2) ? best : -1;
    if (ch >= 0) select(ch);
  }

  // ---------- 面板 ----------
  function formStr(i) {
    const b = i * 9;
    const z = String(feats[b + 2]) + feats[b + 3] + feats[b + 4];
    const two = k => { const a = feats[b + k]; return a + '' + (6 - a); };
    const zs = z.replace(/^0+(\d)/, '$1');
    return `${feats[b]}-${feats[b + 1]}-${zs}-${two(5)}-${two(6)}-${two(7)}-${two(8)}`;
  }

  function ringOf(i) { return ringOfZhu.get(zhushu[i]) || 1; }

  function select(i) {
    sel = i;
    render(false);
    const b = i * 9;
    const he = feats[b], kua = feats[b + 1];
    const z1 = feats[b + 2], z2 = feats[b + 3], z3 = feats[b + 4];
    const zh = feats[b + 5], oe = feats[b + 6], dx = feats[b + 7], hw = feats[b + 8];
    const n = zhushu[i];

    $('empty').hidden = true;
    $('detail').hidden = false;

    $('dno').textContent = `序号 #${(i + 1).toLocaleString('en-US')} / ${N.toLocaleString('en-US')}　·　第 ${ringOf(i)} 环（${n} 注）`;
    $('dform').textContent = formStr(i);
    $('dzhu').innerHTML = `注数 = <b>${n}</b> 注 　→ 满足这 7 项指标的红球组合共 ${n} 组`;

    // 不单独写「开过」：期号写在前面，例如「2015117开过」
    const recs = drawn[i];
    $('ddrawn').textContent = recs
      ? recs.map(r => r[0]).join('、') + '开过'
      : '历史上从未开出';

    $('chips').innerHTML = [
      `和值 <b>${he}</b>`, `跨度 <b>${kua}</b>`,
      `3区比 <b>${z1}:${z2}:${z3}</b>`, `质合比 <b>${zh}:${6 - zh}</b>`,
      `奇偶比 <b>${oe}:${6 - oe}</b>`, `大小比 <b>${dx}:${6 - dx}</b>`,
      `红尾比 <b>${hw}:${6 - hw}</b>`,
    ].map(t => `<span class="chip">${t}</span>`).join('');

    // 红球串 → 开出它的期号（同一注可能开出过多次，比如 2003033 和 2023053）
    const drawnRed = new Map();
    if (recs) for (const r of recs) {
      const k = r[2].trim();
      drawnRed.set(k, (drawnRed.get(k) || []).concat(r[0]));
    }
    if (!combos) {          // 组合数据还在下载：先把详情画出来，到位后自动重画列表
      $('list').innerHTML = '<div class="empty" style="padding:18px 14px">正在载入红球组合数据……</div>';
      $('lcount').textContent = '载入中';
      $('list').scrollTop = 0;
      if (combosP) combosP.then(() => { if (sel === i) select(i); });
      return;
    }
    let html = '';
    for (let k = 0; k < n; k++) {
      const p = (offsets[i] + k) * 6;
      const balls = [combos[p], combos[p + 1], combos[p + 2], combos[p + 3], combos[p + 4], combos[p + 5]];
      const key = balls.map(pad2).join(' ');
      const on = picked.has(key);
      // 标签不单独写「开过」，直接写成：2015117开过
      const qs = drawnRed.get(key);
      const tag = qs ? `<span class="tag">${qs.join('、')}开过</span>` : '';
      html += `<div class="row${on ? ' on' : ''}" data-key="${key}">` +
        `<span class="num">${k + 1}</span>` +
        `<span class="balls">${balls.map(v => `<span class="b">${pad2(v)}</span>`).join('')}</span>` +
        tag +
        `<span class="tick">✓</span></div>`;
    }
    $('list').innerHTML = html;
    updateLcount();
    $('list').scrollTop = 0;
  }

  // ---------- 购物车 ----------
  // 列表标题：「共 n 注」+（这个球里已经勾了 k 注）→「共 8 注 · 本球已选 2 注」
  function updateLcount() {
    if (sel < 0) return;
    const n = zhushu[sel];
    const on = $('list').querySelectorAll('.row.on').length;
    $('lcount').textContent = `共 ${n} 注` + (on ? ` · 本球已选 ${on} 注` : '');
  }

  function updateCart() {
    const c = picked.size;
    $('cartinfo').innerHTML = `已选 <b>${c}</b> 注 · <b>${c * 2}</b> 元`;
    $('showcart').textContent = c ? `已选清单 ${c}` : '已选清单';
    savePicked();
    if (!$('cpsheet').hidden) renderCartSheet();
    drawSel();                       // 重画「来源球」的琥珀色标记环
  }

  function toggleRow(row) {
    const key = row.dataset.key;
    if (picked.has(key)) picked.delete(key); else picked.set(key, sel);
    row.classList.toggle('on', picked.has(key));
    updateLcount();
    updateCart();
  }

  // ---------- 已选清单（按来源球分组，可删单注 / 回到那个球） ----------
  // 商品是「某一注红球」，但用户是按球（形式）一球一球挑的：同一个球可能勾几注，
  // 然后换另一个球再勾几注。勾多了想删几注时，光看「已选 7 注」根本想不起当初是
  // 在哪个球上勾的 → 所以清单按来源球分组，每组一个「回到该球」按钮。
  function renderCartSheet() {
    const groups = new Map();                 // 来源球 i → [key...]
    for (const [key, i] of picked) {
      if (!groups.has(i)) groups.set(i, []);
      groups.get(i).push(key);
    }
    if (!groups.size) {
      $('cplist').innerHTML = '<div class="empty" style="padding:22px 16px">还没勾选任何注。<br>在球阵里点一个球，右侧列表里勾选即可。</div>';
      $('cpsum').textContent = '';
      return;
    }
    let html = '';
    const arr = [...groups.entries()].sort((a, b) => a[0] - b[0]);
    for (const [i, keys] of arr) {
      keys.sort();
      const recs = drawn[i];
      const tag = recs ? `<span class="tag">${recs.map(r => r[0]).join('、')}开过</span>` : '';
      html += `<div class="cpgrp">` +
        `<div class="cph">` +
        `<span class="cpform">${formStr(i)}</span>` +
        `<span class="cpmeta">#${(i + 1).toLocaleString('en-US')} · 第 ${ringOf(i)} 环 · 本球${zhushu[i]}注中已选 ${keys.length}</span>` +
        tag +
        `<button class="cpgo" data-i="${i}">回到该球 ↺</button>` +
        `</div>`;
      for (const k of keys) {
        html += `<div class="cprow"><span class="balls">${k.split(' ').map(v => `<span class="b">${v}</span>`).join('')}</span>` +
          `<button class="cpdel" data-key="${k}" aria-label="删除这一注">✕</button></div>`;
      }
      html += `</div>`;
    }
    $('cplist').innerHTML = html;
    $('cpsum').textContent = `${picked.size} 注 · 来自 ${groups.size} 个球`;
  }

  function removePick(key) {
    if (!picked.delete(key)) return;
    const row = $('list').querySelector(`.row[data-key="${key}"]`);
    if (row) row.classList.remove('on');
    updateLcount();
    updateCart();
  }

  function openSheet() {
    $('cpsheet').hidden = false;
    renderCartSheet();
  }
  function closeSheet() { $('cpsheet').hidden = true; }

  // 记住勾选：刷新页面 / 第二天打开还在（浏览器本地存储，不上传）
  function savePicked() {
    try {
      localStorage.setItem('ssq_picked_v1', JSON.stringify([...picked]));
    } catch (e) {}
  }
  function loadPicked() {
    try {
      const s = localStorage.getItem('ssq_picked_v1');
      if (!s) return;
      const arr = JSON.parse(s);
      if (!Array.isArray(arr)) return;
      for (const it of arr) {
        if (!Array.isArray(it)) continue;
        const k = it[0], i = it[1] | 0;
        if (typeof k === 'string' && /^\d\d( \d\d){5}$/.test(k) && i >= 0 && i < N) picked.set(k, i);
      }
    } catch (e) {}
  }

  // 回到某个球：把它移到画布中心、放大到能看清、然后选中（右侧列出它的全部注数）
  function revealBall(i) {
    if (i < 0 || i >= N) return;
    scale = Math.max(scale, fitScale * 12);
    ox = cv.width / 2 - coords[i * 2] * scale;
    oy = cv.height / 2 - coords[i * 2 + 1] * scale;
    select(i);
  }

  // ---------- 手势 ----------
  // ---------- 指标筛选（多选 + 级联置灰：搭配不出的取值直接变暗） ----------
  // 数据来自 data/feats.bin：每个形式 9 个字节
  //   [0]和值 [1]跨度 [2][3][4]一区/二区/三区个数 [5]质数个数 [6]奇数个数 [7]大号个数(≥17) [8]大尾个数(尾≥5)
  // 口径与球阵完全一致（1 算质数、17 起算大、红尾 5–9 为大尾）。形式 = 这 7 项全同的注的集合，
  // 所以「筛形式」就等于「筛注」，而形式只有 338,989 个，比 1,107,568 注少 3 倍多，且特征已经
  // 算好存好，不用每次重新算 → 毫秒级。
  // 多选语义：同一项里选多个值 = 「满足其中任意一个」（并集）；不同项之间 = 「同时满足」（交集）。
  // 防呆原理：每选/取消一个取值，就按「去掉这一项、其余条件全满足」的子集重新统计每个取值还剩
  // 多少形式，剩 0 个的取值标暗；点暗的会告诉你冲突在哪。这样「选了一堆条件、点筛选却空的」
  // 根本发生不了——因为空的那条路一开始就点不下去。
  const FM = [
    { name: '和值',   max: 184, get: b => feats[b],      lbl: v => '' + v },
    { name: '跨度',   max: 33,  get: b => feats[b + 1],  lbl: v => '' + v },
    { name: '3区比',  max: 667, get: b => feats[b + 2] * 100 + feats[b + 3] * 10 + feats[b + 4],
      lbl: v => Math.floor(v / 100) + ':' + (Math.floor(v / 10) % 10) + ':' + (v % 10) },
    { name: '质合比', max: 7, get: b => feats[b + 5], lbl: v => v + ':' + (6 - v) },
    { name: '奇偶比', max: 7, get: b => feats[b + 6], lbl: v => v + ':' + (6 - v) },
    { name: '大小比', max: 7, get: b => feats[b + 7], lbl: v => v + ':' + (6 - v) },
    { name: '红尾比', max: 7, get: b => feats[b + 8], lbl: v => v + ':' + (6 - v) },
  ];
  let fMask = null;                          // 每个指标：Uint8Array(max)，1 = 这个取值已选
  let fNsel = null;                          // 每个指标选了几个值
  let fBase = null;                          // 无筛选时每个取值有多少形式
  let fCnts = null;                          // 当前条件下每个指标「还能选哪些值、各剩多少」
  let fHits = null;                          // 命中的形式序号（无筛选时 null → 球阵不画环）
  let fZhu = 0;                              // 命中形式的注数合计
  let fMsgT = 0;
  const F_HL_MAX = 6000;                     // 命中的球最多逐个画环，再多就只在球阵上看分布

  function fAny() { for (let k = 0; k < 7; k++) if (fNsel[k]) return true; return false; }
  function fFmt(n) { return n >= 10000 ? Math.round(n / 1000) + 'k' : n >= 1000 ? (n / 1000).toFixed(1) + 'k' : '' + n; }

  function formLbl(i) {
    const b = i * 9; const t = k => feats[b + k] + ':' + (6 - feats[b + k]);
    return feats[b] + '-' + feats[b + 1] + '-' + feats[b + 2] + ':' + feats[b + 3] + ':' + feats[b + 4] +
      '-' + t(5) + '-' + t(6) + '-' + t(7) + '-' + t(8);
  }

  function fMsg(t) {
    const el = $('fmsg');
    clearTimeout(fMsgT);
    if (!t) { el.classList.remove('on'); return; }
    el.textContent = t; el.classList.add('on');
    fMsgT = setTimeout(() => el.classList.remove('on'), 3200);
  }

  // 是否命中：每个指标只要选过，就要求取值落在已选集合里（同项多选取并集，不同项取交集）
  function fHit(b) {
    for (let k = 0; k < 7; k++) {
      if (fNsel[k] && !fMask[k][FM[k].get(b)]) return false;
    }
    return true;
  }
  // 去掉某一项的约束后再判断：用来算「这一项还能换/再加哪些值」
  function fHitSkip(b, skip) {
    for (let k = 0; k < 7; k++) {
      if (k === skip || !fNsel[k]) continue;
      if (!fMask[k][FM[k].get(b)]) return false;
    }
    return true;
  }

  function initFilter() {
    fMask = []; fNsel = new Int8Array(7); fBase = [];
    for (let k = 0; k < 7; k++) { fMask.push(new Uint8Array(FM[k].max)); fBase.push(new Uint32Array(FM[k].max)); }
    for (let i = 0; i < N; i++) {
      const b = i * 9;
      for (let k = 0; k < 7; k++) fBase[k][FM[k].get(b)]++;
    }
    let html = '';
    for (let k = 0; k < 7; k++) {
      const m = FM[k], c = fBase[k];
      html += '<div class="frow"><div class="fname">' + m.name + '</div><div class="fchips" data-k="' + k + '">';
      for (let v = 0; v < m.max; v++) {
        if (!c[v]) continue;
        html += '<button class="fchip" data-k="' + k + '" data-v="' + v + '">' + m.lbl(v) + '<i></i></button>';
      }
      html += '</div></div>';
    }
    $('frows').innerHTML = html;

    // 点 chip：可用的 → 选中/取消（多选，可同时选多个值）；暗的 → 说明为什么不行（不改变选择）
    $('frows').addEventListener('click', e => {
      const el = e.target.closest('.fchip');
      if (!el) return;
      const k = +el.dataset.k, v = +el.dataset.v;
      if (el.classList.contains('off')) {
        fMsg('「' + FM[k].name + ' ' + FM[k].lbl(v) + '」和已选条件搭配不出任何组合 —— 换个值，或先把已选的条件取消');
        return;
      }
      if (fMask[k][v]) { fMask[k][v] = 0; fNsel[k]--; }
      else { fMask[k][v] = 1; fNsel[k]++; }
      fMsg('');
      fRecompute();
    });
    $('fbtn').onclick = () => { if ($('fsheet').hidden) openFilter(); else closeFilter(); };
    $('fclose').onclick = closeFilter;
    $('fclear').onclick = () => {
      for (let k = 0; k < 7; k++) { fMask[k].fill(0); fNsel[k] = 0; }
      fMsg(''); fRecompute();
    };
    $('flist').addEventListener('click', e => {
      const it = e.target.closest('.fitem');
      if (!it) return;
      closeFilter();
      revealBall(+it.dataset.i);
    });
    fRecompute();
  }

  function openFilter() { $('fsheet').hidden = false; if (!fCnts) fRecompute(); drawSel(); }
  function closeFilter() { $('fsheet').hidden = true; }

  function fRecompute() {
    const any = fAny();
    const cnts = [];
    for (let k = 0; k < 7; k++) cnts.push(new Uint32Array(FM[k].max));

    if (!any) {
      for (let k = 0; k < 7; k++) cnts[k].set(fBase[k]);
      fHits = null; fZhu = TOTAL;
    } else {
      const hits = [];
      let zs = 0;
      for (let i = 0; i < N; i++) {
        const b = i * 9;
        if (fHit(b)) { hits.push(i); zs += zhushu[i]; }
      }
      fHits = hits; fZhu = zs;
      // 每个指标「还能选哪些值」：去掉它自己的约束重新数一遍
      for (let k = 0; k < 7; k++) {
        const c = cnts[k], g = FM[k].get;
        for (let i = 0; i < N; i++) {
          const b = i * 9;
          if (fHitSkip(b, k)) c[g(b)]++;
        }
      }
    }
    fCnts = cnts;
    fRender();
  }

  function fRender() {
    const c = fCnts, chips = $('frows').getElementsByClassName('fchip');
    let nsel = 0;
    for (let k = 0; k < 7; k++) nsel += fNsel[k];
    for (let j = 0; j < chips.length; j++) {
      const el = chips[j], k = +el.dataset.k, v = +el.dataset.v, n = c[k][v];
      el.classList.toggle('off', !n);
      el.classList.toggle('on', !!fMask[k][v]);
      el.firstElementChild.textContent = n ? fFmt(n) : '';
    }
    const any = nsel > 0;
    $('fsum').textContent = any
      ? '命中 ' + fHits.length.toLocaleString('en-US') + ' 个形式 · ' + fZhu.toLocaleString('en-US') + ' 注'
      : '全部 ' + N.toLocaleString('en-US') + ' 个形式 · ' + TOTAL.toLocaleString('en-US') + ' 注';
    $('fbtn').classList.toggle('act', any);
    $('fclear').textContent = any ? '清空 (' + nsel + ')' : '清空';
    fRenderList();
    drawSel();
  }

  function fRenderList() {
    if (!fHits) { $('flist').innerHTML = ''; return; }
    const arr = fHits.slice().sort((x, y) => zhushu[y] - zhushu[x] || x - y);
    const lim = Math.min(arr.length, 200);
    let h = '<div class="fbar">命中的形式（按注数从多到少' + (arr.length > lim ? '，先列 200 个' : '') + '）· 点一下 → 跳到球阵</div>';
    for (let j = 0; j < lim; j++) {
      const i = arr[j], rs = drawn[i];
      h += '<div class="fitem" data-i="' + i + '"><span class="fform">' + formLbl(i) + '</span>' +
        '<span class="fzhu">' + zhushu[i] + ' 注</span>' +
        (rs ? '<span class="tag">' + rs.map(r => r[0]).join('、') + '开过</span>' : '') + '</div>';
    }
    if (arr.length > lim) h += '<div class="fbar">还有 ' + (arr.length - lim).toLocaleString('en-US') + ' 个没列出，把条件再收一收。</div>';
    $('flist').innerHTML = h;
  }

  function bindEvents() {
    cv.addEventListener('pointerdown', e => {
      cv.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pointers.size === 1) {
        drag = { x: e.clientX, y: e.clientY, ox, oy, moved: 0 };
      } else if (pointers.size === 2) {
        const p = [...pointers.values()];
        pinch = {
          d: Math.hypot(p[0].x - p[1].x, p[0].y - p[1].y),
          cx: (p[0].x + p[1].x) / 2, cy: (p[0].y + p[1].y) / 2,
          scale, ox, oy,
        };
        drag = null;
      }
    });

    cv.addEventListener('pointermove', e => {
      if (!pointers.has(e.pointerId)) return;
      pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pinch && pointers.size === 2) {
        const p = [...pointers.values()];
        const d = Math.hypot(p[0].x - p[1].x, p[0].y - p[1].y);
        const k = Math.max(0.2, Math.min(5, d / Math.max(1, pinch.d)));
        applyZoom(pinch.scale * k, pinch.cx, pinch.cy, pinch.scale, pinch.ox, pinch.oy, true);
        return;
      }
      if (drag) {
        const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
        drag.moved = Math.max(drag.moved, Math.hypot(dx, dy));
        ox = drag.ox + dx * dpr;
        oy = drag.oy + dy * dpr;
        requestFast();
      }
    });

    const endPointer = e => {
      // 抬手时指尖常会带 5~10 css px 的滑动，阈值给 12 css px 免得「点了但没反应」
      if (drag && pointers.size === 1 && drag.moved < 12) {
        const r = cv.getBoundingClientRect();
        pick(e.clientX - r.left, e.clientY - r.top);
      }
      pointers.delete(e.pointerId);
      if (pointers.size < 2) pinch = null;
      if (pointers.size === 0) drag = null;
      if (pointers.size === 0) requestFull();
    };
    cv.addEventListener('pointerup', endPointer);
    cv.addEventListener('pointercancel', e => {
      pointers.delete(e.pointerId); drag = null; pinch = null; requestFull();
    });

    cv.addEventListener('wheel', e => {
      e.preventDefault();
      const r = cv.getBoundingClientRect();
      const k = Math.exp(-e.deltaY * 0.0018);
      applyZoom(scale * k, e.clientX - r.left, e.clientY - r.top, scale, ox, oy, true);
      clearTimeout(wheelTimer);
      wheelTimer = setTimeout(requestFull, 160);
    }, { passive: false });

    $('zin').onclick = () => { applyZoom(scale * 1.7, cv.width / (2 * dpr), cv.height / (2 * dpr), scale, ox, oy, false); };
    $('zout').onclick = () => { applyZoom(scale / 1.7, cv.width / (2 * dpr), cv.height / (2 * dpr), scale, ox, oy, false); };
    $('zfit').onclick = () => { fit(); };

    $('qgo').onclick = locateQi;
    $('q').addEventListener('keydown', e => { if (e.key === 'Enter') locateQi(); });

    $('list').addEventListener('click', e => {
      const row = e.target.closest('.row');
      if (row) toggleRow(row);
    });

    $('clear').onclick = () => {
      picked.clear();
      document.querySelectorAll('#list .row.on').forEach(r => r.classList.remove('on'));
      updateLcount();
      updateCart();
    };

    // 已选清单：展开/收起、删单注、回到来源球
    $('showcart').onclick = () => { if ($('cpsheet').hidden) openSheet(); else closeSheet(); };
    $('cpclose').onclick = closeSheet;
    $('cplist').addEventListener('click', e => {
      const del = e.target.closest('.cpdel');
      if (del) { removePick(del.dataset.key); return; }
      const go = e.target.closest('.cpgo');
      if (go) { closeSheet(); revealBall(+go.dataset.i); }
    });

    $('copy').onclick = async () => {
      const arr = [...picked.keys()].sort();
      if (!arr.length) return;
      const text = arr.join('\n');
      try { await navigator.clipboard.writeText(text); } catch (err) {
        const ta = document.createElement('textarea');
        ta.value = text; ta.style.position = 'fixed'; ta.style.opacity = '0';
        document.body.appendChild(ta); ta.select();
        try { document.execCommand('copy'); } catch (e2) {}
        ta.remove();
      }
      const b = $('copy'); const old = b.textContent;
      b.textContent = `已复制 ${arr.length} 注`; setTimeout(() => (b.textContent = old), 1200);
    };

    // ---------- 思路讲解视频 ----------
    // 视频几十 MB，不在首屏加载：点「▶」时才设 src（手机流量友好）。
    const vid = $('vid');
    const SINGLE = !!window.__SINGLE;
    const VID_BASE = SINGLE ? 'https://funnycccc.github.io/ssq-balls/video/' : 'video/';
    function videoSrc() {
      let want = '';
      try { want = localStorage.getItem('ssq_vq') || ''; } catch (e) {}
      if (want === '720' || want === '1080') return VID_BASE + 'ssq_' + want + '.mp4';
      const w = Math.min(window.screen ? screen.width : 1024, window.innerWidth || 1024);
      const conn = navigator.connection && navigator.connection.effectiveType;
      const slow = !!conn && /(^|-)(2g|3g)$/.test(conn);
      return VID_BASE + (slow || w < 720 ? 'ssq_720.mp4' : 'ssq_1080.mp4');
    }
    function markQ() {
      const cur = (vid.getAttribute('src') || '').indexOf('1080') >= 0 ? '1080' : '720';
      document.querySelectorAll('#vq button').forEach(b => b.classList.toggle('on', b.dataset.q === cur));
    }
    document.querySelectorAll('#vq button').forEach(b => {
      b.onclick = () => {
        const q = b.dataset.q;
        try { localStorage.setItem('ssq_vq', q); } catch (e) {}
        if ((vid.getAttribute('src') || '').indexOf(q) >= 0) { markQ(); return; }
        const t = vid.currentTime || 0;
        const seek = () => { try { vid.currentTime = t; } catch (e) {} vid.removeEventListener('loadedmetadata', seek); };
        vid.addEventListener('loadedmetadata', seek);
        vid.src = VID_BASE + 'ssq_' + q + '.mp4';
        vid.load();
        markQ();
      };
    });
    function openVideo() {
      const qis = [...drawnByQi.keys()];
      const latest = qis.length ? Math.max(...qis) : 0;
      $('vsync').textContent = latest ? `· 同步至第 ${latest} 期（${(meta.draws || qis.length).toLocaleString('en-US')} 期开奖）` : '';
      $('vnote').innerHTML = '95 秒讲完这套思路：7 项指标怎么定义 → 338,989 种红球形式怎么排成 70 个环 → 2003–2026 每期开奖点亮哪个球 → 每种形式对应几注红球（注数越多越靠中心，越少越靠外环）。' +
        (SINGLE ? '（单文件版从 GitHub 在线播放，需联网）' : '');
      vid.poster = VID_BASE + 'poster.jpg';
      // 先让弹层可见，再设 src / load()：WebKit 不会给 display:none 容器里的 <video> 起加载
      $('vmodal').hidden = false;
      if (!vid.getAttribute('src')) {
        vid.src = videoSrc();
        // 延迟一拍再 load()：刚设完 src 立刻 load 在这版 WebKit 里起不来
        setTimeout(() => { try { vid.load(); } catch (e) {} }, 0);
      }
      markQ();
    }
    function closeVideo() {
      $('vmodal').hidden = true;
      try { vid.pause(); } catch (e) {}
    }
    $('vbtn').onclick = openVideo;
    $('vclose').onclick = closeVideo;
    $('vmodal').addEventListener('click', e => { if (e.target === $('vmodal')) closeVideo(); });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape') { if (!$('vmodal').hidden) closeVideo(); if (!$('cpsheet').hidden) closeSheet(); if (!$('fsheet').hidden) closeFilter(); }
    });
  }

  function applyZoom(newScale, cssX, cssY, baseScale, baseOx, baseOy, fast) {
    const minS = fitScale * 0.8, maxS = 100 * dpr;
    newScale = Math.max(minS, Math.min(maxS, newScale));
    const px = cssX * dpr, py = cssY * dpr;
    const k = newScale / baseScale;
    ox = px - (px - baseOx) * k;
    oy = py - (py - baseOy) * k;
    scale = newScale;
    if (fast) requestFast(); else render(false);
  }

  function locateQi() {
    const v = parseInt($('q').value.replace(/\D/g, ''), 10);
    if (!v) return;
    const i = drawnByQi.get(v);
    if (i == null) { $('q').value = ''; $('q').placeholder = `没找到 ${v} 期`; return; }
    revealBall(i);
  }

  boot().catch(err => {
    document.body.innerHTML = '<pre style="color:#f88;padding:20px;white-space:pre-wrap">加载失败：' + err + '</pre>';
  });
})();
