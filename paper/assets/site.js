/* Research site private preview client: mobile menu, Beta-Binomial forecast figure,
 * and cross-edition "Find a result" lookup over local lookup.json.
 * Zero external requests, zero CDNs, zero inline scripts.
 */
(function () {
  "use strict";

  function $(id) {
    return document.getElementById(id);
  }

  function esc(str) {
    return String(str === null || str === undefined ? "" : str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  // --- 0. BibTeX citation disclosure & copy buttons ---
  var citationBox = $("cite");
  if (citationBox && citationBox.tagName === "DETAILS") {
    function revealCitation() {
      if (window.location.hash === "#cite") citationBox.open = true;
    }
    revealCitation();
    window.addEventListener("hashchange", revealCitation);
    document.addEventListener("click", function (ev) {
      if (ev.target && typeof ev.target.closest === "function" && ev.target.closest('a[href="#cite"]')) {
        citationBox.open = true;
      }
    });
    citationBox.querySelectorAll("button[aria-controls]").forEach(function (btn) {
      var targetEntry = $(btn.getAttribute("aria-controls"));
      var statusEl = $(btn.getAttribute("aria-describedby"));
      if (!targetEntry || !statusEl) return;
      btn.hidden = false;
      btn.addEventListener("click", function () {
        var text = targetEntry.textContent || "";
        if (navigator.clipboard && typeof navigator.clipboard.writeText === "function" && window.isSecureContext) {
          navigator.clipboard.writeText(text).then(function () {
            statusEl.textContent = "BibTeX copied.";
          }).catch(function () {
            if (window.getSelection) {
              var sel = window.getSelection();
              sel.removeAllRanges();
              var rng = document.createRange();
              rng.selectNodeContents(targetEntry);
              sel.addRange(rng);
            }
            statusEl.textContent = "Entry selected. Use your device’s Copy command.";
          });
        } else {
          if (window.getSelection) {
            var sel = window.getSelection();
            sel.removeAllRanges();
            var rng = document.createRange();
            rng.selectNodeContents(targetEntry);
            sel.addRange(rng);
          }
          statusEl.textContent = "Entry selected. Use your device’s Copy command.";
        }
      });
      citationBox.addEventListener("toggle", function () {
        statusEl.textContent = "";
      });
    });
  }

  // --- 1. Mobile navigation drawer ---
  var rail = $("rail");
  var toggle = $("toggle");

  function setMenu(open) {
    if (!rail || !toggle) return;
    if (open) rail.setAttribute("data-open", "");
    else rail.removeAttribute("data-open");
    toggle.setAttribute("aria-expanded", String(Boolean(open)));
  }

  if (rail && toggle) {
    toggle.addEventListener("click", function () {
      setMenu(!rail.hasAttribute("data-open"));
    });

    document.addEventListener("keydown", function (ev) {
      if (ev.key === "Escape" && rail.hasAttribute("data-open")) {
        setMenu(false);
        toggle.focus();
      }
    });

    document.addEventListener("click", function (ev) {
      if (!rail.contains(ev.target)) {
        setMenu(false);
      } else if (ev.target.closest("nav a")) {
        setMenu(false);
      }
    });
  }

  // Keep the same native contents menu usable from deep in a long paper.
  var contentsMenu = $("contents");
  var readerTools = $("reader-tools");
  if (readerTools && contentsMenu) {
    var contentsToggle = contentsMenu.querySelector("summary");
    var shortcut = document.createElement("button");
    shortcut.type = "button";
    shortcut.id = "reader-shortcut";
    shortcut.textContent = "↑ Contents";
    shortcut.hidden = true;
    shortcut.setAttribute("aria-controls", "contents");
    document.body.appendChild(shortcut);
    if ("IntersectionObserver" in window) {
      new IntersectionObserver(function (entries) {
        shortcut.hidden = entries[0].boundingClientRect.bottom >= 0;
      }).observe(contentsToggle);
    }
    shortcut.addEventListener("click", function () {
      contentsMenu.open = true;
      contentsToggle.focus({ preventScroll: true });
      contentsToggle.scrollIntoView({ block: "start" });
    });
    document.addEventListener("click", function (ev) {
      if (ev.target === shortcut) return;
      if (!contentsMenu.contains(ev.target) || ev.target.closest("a")) contentsMenu.open = false;
    });
    document.addEventListener("keydown", function (ev) {
      if (ev.key === "Escape" && contentsMenu.open) {
        contentsMenu.open = false;
        contentsToggle.focus();
      }
    });

    function prepareSearch() {
      var input = $("lr-quick-lookup");
      if (!input) return false;
      var first = readerTools.querySelector(".lr-quick-btn");
      if (first) input.placeholder = "e.g. " + first.textContent.trim();
      var label = readerTools.querySelector(".lr-lookup-label");
      if (label) label.textContent = "Printed reference";
      return true;
    }
    if (!prepareSearch()) {
      var observer = new MutationObserver(function () {
        if (prepareSearch()) observer.disconnect();
      });
      observer.observe(readerTools, { childList: true, subtree: true });
    }
  }

  // --- 2. Interactive Beta-Binomial forecast figure (home page) ---
  var stepInput = $("step");
  var chartSvg = $("chart");
  var gapEl = $("gap");
  var nLabelEl = $("n");

  if (stepInput && chartSvg && gapEl && nLabelEl) {
    var seed = 126;
    var heads = [0];
    for (var k = 1; k <= 100; k++) {
      seed = (48271 * seed) % 2147483647;
      heads.push(heads[k - 1] + (seed / 2147483647 < 0.54 ? 1 : 0));
    }

    function drawChart() {
      var n = Math.max(0, Math.min(100, Number(stepInput.value) || 0));
      var x = function (i) { return 40 + 3.98 * i; };
      var y = function (p) { return 191 - 176 * p; };
      var pred = function (i, prior) { return (heads[i] + prior) / (i + 10); };
      var poly = function (prior, to) {
        var pts = [];
        for (var i = 0; i <= to; i++) {
          pts.push(x(i).toFixed(2) + "," + y(pred(i, prior)).toFixed(2));
        }
        return pts;
      };
      var colors = ["#00796b", "#37474f"];
      var g = '<title id="figlabel">Predicted probability of heads. ' + n + " tosses with " + heads[n] + " heads.</title>";
      [0.2, 0.5, 0.8].forEach(function (p) {
        var yp = y(p);
        g += '<path d="M40 ' + yp + ' H438" stroke="#c3d0d1" stroke-dasharray="3 4"/>';
        g += '<text x="0" y="' + (yp + 4) + '">' + Math.round(100 * p) + "%</text>";
      });
      var band = poly(2, n).concat(poly(8, n).reverse()).join(" ");
      g += '<polygon fill="#b2dfdb" opacity=".86" points="' + band + '"/>';
      g += '<path stroke="#78909c" d="M' + x(n).toFixed(2) + ' 12 V190"/>';
      [2, 8].forEach(function (prior, idx) {
        var yy = y(pred(n, prior));
        var c = colors[idx];
        var ty = yy + (idx === 1 ? -9 : 16);
        g += '<polyline fill="none" stroke="' + c + '" opacity=".22" stroke-width="1.6" points="' + poly(prior, 100).join(" ") + '"/>';
        g += '<polyline fill="none" stroke="' + c + '" stroke-linejoin="round" stroke-width="2.4" points="' + poly(prior, n).join(" ") + '"/>';
        g += '<circle cx="' + x(n).toFixed(2) + '" cy="' + yy.toFixed(2) + '" fill="' + c + '" r="4.4" stroke="#fafbfb" stroke-width="1.5"/>';
        g += '<text x="' + (x(n) + 8).toFixed(2) + '" y="' + ty.toFixed(2) + '" class="val" style="fill:' + c + ';paint-order:stroke;stroke:#fafbfb;stroke-width:5px">' + (100 * pred(n, prior)).toFixed(1) + "%</text>";
      });
      g += '<text x="40" y="202">0</text><text x="239" y="202" text-anchor="middle">50</text><text x="438" y="202" text-anchor="end">100 tosses</text>';
      chartSvg.innerHTML = g;
      gapEl.textContent = (600 / (n + 10)).toFixed(1) + " points apart";
      nLabelEl.textContent = n + " tosses \u00b7 " + heads[n] + " heads";
    }

    stepInput.addEventListener("input", drawChart);
    stepInput.addEventListener("change", drawChart);
    drawChart();
  }

  // --- 3. Cross-edition "Find a result" & return navigation (paper pages + dedicated /find/) ---
  var lookupPanel = $("find");
  if (!lookupPanel) return;

  var lookupMode = lookupPanel.getAttribute("data-lookup-mode") || "paper";
  var isGlobalMode = lookupMode === "global";
  var isSinglePaper = lookupPanel.getAttribute("data-single-paper") === "1";
  var paperSelect = $("pickpaper");
  var singlePickerEl = $("pickpaper-single");
  var pickerList = $("pickpaper-list");
  var pickerValueEl = $("pickpaper-value");
  var paperLinkEl = $("find-paper-link");
  var examplesEl = $("examples");
  var editionSelect = $("edition");
  var queryInput = $("query");
  var hitsEl = $("hits");
  var findNavLink = $("findNav");
  var paperSlug = lookupPanel.getAttribute("data-paper") || "";
  var singlePaperTitle = singlePickerEl ? (singlePickerEl.textContent || "").trim() : "";
  var staticFallbackHitsHtml = !isGlobalMode && hitsEl ? hitsEl.innerHTML : "";
  var activeSlug = paperSlug;
  var defaultQuery = queryInput ? queryInput.value.trim() : "";
  var lookupData = null;
  var entriesById = {};
  var entryIndex = [];
  var lookupCache = {};
  var paperMetaBySlug = {};
  var optionEls = [];
  var showAllLimit = false;
  var returnStorageKey = activeSlug ? "rp-lookup:" + activeSlug : "";
  var activeFetchToken = 0;
  var inFlightSlug = "";
  var loadFailed = false;
  var userEditedDuringLoad = false;

  if (pickerList && typeof pickerList.querySelectorAll === "function") {
    optionEls = Array.prototype.slice.call(pickerList.querySelectorAll('[role="option"]'));
    optionEls.forEach(function (opt) {
      var slug = opt.getAttribute("data-value") || "";
      if (!slug) return;
      var exList = [];
      try {
        exList = JSON.parse(opt.getAttribute("data-examples") || "[]");
      } catch (e) {}
      paperMetaBySlug[slug] = {
        slug: slug,
        title: (opt.textContent || "").trim(),
        examples: Array.isArray(exList) ? exList : []
      };
    });
  }
  if (paperSlug && singlePaperTitle && !paperMetaBySlug[paperSlug]) {
    paperMetaBySlug[paperSlug] = {
      slug: paperSlug,
      title: singlePaperTitle,
      examples: []
    };
  }

  function getPaperTitle(slug) {
    return (
      (lookupData && lookupData.paper && lookupData.paper.id === slug && lookupData.paper.title) ||
      (paperMetaBySlug[slug] && paperMetaBySlug[slug].title) ||
      (slug === paperSlug ? singlePaperTitle : "") ||
      ""
    );
  }

  function renderOverviewLinkHtml(slug) {
    var fullTitle = getPaperTitle(slug);
    var aria = fullTitle
      ? ' aria-label="Open paper overview: ' + esc(fullTitle) + '"'
      : ' aria-label="Open paper overview"';
    return '<a href="../' + esc(encodeURIComponent(slug)) + '/"' + aria + ">Open paper overview \u2192</a>";
  }

  function currentAssetPrefix() {
    if (isGlobalMode && activeSlug) {
      return "../" + encodeURIComponent(activeSlug) + "/";
    }
    return "";
  }

  var copyLiveEl = document.createElement("span");
  copyLiveEl.className = "sr-only";
  copyLiveEl.setAttribute("role", "status");
  copyLiveEl.setAttribute("aria-live", "polite");
  copyLiveEl.style.position = "absolute";
  copyLiveEl.style.width = "1px";
  copyLiveEl.style.height = "1px";
  copyLiveEl.style.overflow = "hidden";
  copyLiveEl.style.clip = "rect(0, 0, 0, 0)";
  copyLiveEl.style.whiteSpace = "nowrap";
  lookupPanel.appendChild(copyLiveEl);

  function announce(msg) {
    copyLiveEl.textContent = "";
    window.setTimeout(function () {
      copyLiveEl.textContent = msg;
    }, 20);
  }

  var KIND_ABBREV = [
    [/\bthms?(?:\.(?=\s|\(|$)|\b)/g, "theorem"],
    [/\blems?(?:\.(?=\s|\(|$)|\b)/g, "lemma"],
    [/\bprops?(?:\.(?=\s|\(|$)|\b)/g, "proposition"],
    [/\bcors?(?:\.(?=\s|\(|$)|\b)/g, "corollary"],
    [/\bdefns?(?:\.(?=\s|\(|$)|\b)/g, "definition"],
    [/\bdefs?(?:\.(?=\s|\(|$)|\b)/g, "definition"],
    [/\bexs?(?:\.(?=\s|\(|$)|\b)/g, "example"],
    [/\brems?(?:\.(?=\s|\(|$)|\b)/g, "remark"],
    [/\bassumps?(?:\.(?=\s|\(|$)|\b)/g, "assumption"],
    [/\bconds?(?:\.(?=\s|\(|$)|\b)/g, "condition"],
    [/\bsecs?(?:\.(?=\s|\(|$)|\b)/g, "section"],
    [/\bapps?(?:\.(?=\s|\(|$)|\b)/g, "appendix"],
    [/\bfigs?(?:\.(?=\s|\(|$)|\b)/g, "figure"],
    [/\btabs?(?:\.(?=\s|\(|$)|\b)/g, "table"],
    [/\btbls?(?:\.(?=\s|\(|$)|\b)/g, "table"],
    [/\bprobs?(?:\.(?=\s|\(|$)|\b)/g, "problem"],
    [/\beqns?(?:\.(?=\s|\(|$)|\b)/g, "display"],
    [/\beqs?(?:\.(?=\s|\(|$)|\b)/g, "display"],
    [/\bequations?(?:\.(?=\s|\(|$)|\b)/g, "display"],
    [/\bdisps?(?:\.(?=\s|\(|$)|\b)/g, "display"]
  ];

  var KIND_WORDS_RE = /\b(theorem|lemma|proposition|corollary|definition|example|remark|assumption|condition|section|appendix|figure|table|problem|display)\(/g;

  function normalizeQuery(str) {
    if (!str) return "";
    var s = String(str).normalize("NFKC").toLowerCase();
    s = s.replace(/[\u2010-\u2015\u2212]/g, "-");
    s = s.replace(/\u00a7\s*/g, "section ");
    s = s.replace(/\s*\(\s*/g, "(").replace(/\s*\)\s*/g, ")");
    s = s.replace(KIND_WORDS_RE, "$1 (");
    s = s.replace(/([0-9])\s+\(([a-z0-9]+)\)/g, "$1($2)");
    return s.replace(/\s+/g, " ").trim();
  }

  function canonicalCitation(str) {
    var s = normalizeQuery(str);
    KIND_ABBREV.forEach(function (pair) {
      s = s.replace(pair[0], pair[1]);
    });
    s = s.replace(KIND_WORDS_RE, "$1 (");
    // Normalize nested comma subparts like 3.5(a, i) or B.2(a, i) -> 3.5(a)(i)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+)\(([a-z]),\s*(i{1,3}|iv|[0-9]+)\)/g, "$1($2)($3)");
    // Normalize 3.5a(i) or 3.5 a(i) -> 3.5(a)(i)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+)\s*([a-z])(\([a-z0-9]+\))/g, "$1($2)$3");
    // Normalize 3.5(a)i or 3.5(a) ii -> 3.5(a)(i) / 3.5(a)(ii)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+\([a-z0-9]+\))\s*(i{1,3}|iv|[a-z]|[0-9]+)\b/g, "$1($2)");
    // Normalize spaced nested subparts like 3.5 a i -> 3.5(a)(i)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+)\s+([a-z])\s+(i{1,3}|iv)\b/g, "$1($2)($3)");
    // Normalize attached letter/Roman subparts like s2.1ii, 5.7ii, b.2ii, c.2a -> s2.1(ii), b.2(ii), c.2(a)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+)(i{1,3}|iv|[a-z])\b/g, "$1($2)");
    // Normalize spaced single subparts like 4.3 1, s2.1 ii, b.2 ii, c.2 a -> 4.3(1), s2.1(ii), b.2(ii), c.2(a)
    s = s.replace(/(\b(?:[a-z]?\d+|[a-z])\.\d+)\s+(i{1,3}|iv|[a-z]|[0-9]+)\b/g, "$1($2)");
    s = s.replace(/\bdisplay\s*\(([^)]+)\)/g, "display ($1)");
    s = s.replace(/\bcondition\s*\(([^)]+)\)/g, "condition ($1)");
    return s.replace(/\s+/g, " ").trim();
  }

  function parenForms(raw) {
    var out = [];
    function add(val) {
      var clean = val ? val.replace(/\s+/g, " ").trim() : "";
      if (clean && out.indexOf(clean) === -1) out.push(clean);
    }
    if (!raw) return out;
    add(raw);
    if (raw.indexOf("(") !== -1) {
      // Spaced form: "theorem 4.3(1)" -> "theorem 4.3 1", "theorem 3.5(a)(i)" -> "theorem 3.5 a i"
      add(raw.replace(/\)\s*\(/g, " ").replace(/[()]/g, " "));
      // Compact alpha-subpart form only when parenthesized token starts with a letter (never turning 4.3(1) into 4.31)
      if (/\([a-z]/i.test(raw) && !/\(\d/.test(raw)) {
        add(raw.replace(/[()]/g, ""));
      }
    }
    return out;
  }

  function editionExactForms(info) {
    var forms = [];
    function push(val) {
      if (val && forms.indexOf(val) === -1) forms.push(val);
    }
    if (!info) return forms;
    if (info.label) {
      var lblNorm = normalizeQuery(info.label);
      var lblCite = canonicalCitation(info.label);
      parenForms(lblNorm).forEach(push);
      parenForms(lblCite).forEach(push);
      var appMatch = lblCite.match(/^section ([a-z](?:\.\d+)*)$/);
      if (appMatch) {
        push("appendix " + appMatch[1]);
      }
    }
    if (info.number !== null && info.number !== undefined && String(info.number).trim()) {
      var numNorm = normalizeQuery(info.number);
      var numCite = canonicalCitation(info.number);
      parenForms(numNorm).forEach(push);
      parenForms(numCite).forEach(push);
      if (numNorm.charAt(0) !== "(") push("(" + numNorm + ")");
    }
    return forms;
  }

  function formatSectionLabel(sec) {
    if (!sec) return "";
    return /^Appendix\b/i.test(sec) ? sec : "Section " + sec;
  }

  function sectionForms(sec) {
    var forms = [];
    function push(val) {
      if (val && forms.indexOf(val) === -1) forms.push(val);
    }
    if (!sec) return forms;
    var secFull = normalizeQuery(formatSectionLabel(sec));
    var secRaw = normalizeQuery(sec);
    var secCite = canonicalCitation(formatSectionLabel(sec));
    push(secFull);
    push(secRaw);
    push(secCite);
    var mApp = secRaw.match(/^appendix\s+([a-z](?:\.\d+)*)$/);
    if (mApp) {
      push("section " + mApp[1]);
      push(mApp[1]);
    }
    var mSecLetter = secRaw.match(/^([a-z](?:\.\d+)*)$/);
    if (mSecLetter) {
      push("appendix " + mSecLetter[1]);
      push("section " + mSecLetter[1]);
    }
    return forms;
  }

  function statusDisplay(entry) {
    if (entry.entry_kind === "passage") {
      if (entry.status === "formalized") return { label: "Formalized passage", muted: false };
      if (entry.status === "excluded") return { label: "Open question / scope note", muted: true };
      return { label: "Not formalized passage", muted: true };
    }
    var map = {
      verified: { label: "Lean verified", muted: false },
      parts: { label: "Multi-part record", muted: false },
      covered: { label: "Covered by parent theorem", muted: false },
      definition: { label: "Lean definition", muted: false },
      assumption: { label: "Assumption", muted: true },
      convention: { label: "Convention", muted: true },
      "not-separate": { label: "No separate Lean statement", muted: true },
      "not-formalized": { label: "Not formalized", muted: true },
      excluded: { label: "Excluded from formalization", muted: true }
    };
    return map[entry.status] || { label: entry.status || "", muted: true };
  }

  function editionShortPdfName(edMeta) {
    if (edMeta.key === "reading") return "Preprint PDF";
    if (edMeta.key === "article") return "Main paper PDF";
    if (edMeta.key === "supplement") return "Supplement PDF";
    return edMeta.name + " PDF";
  }

  function formatSummaryText(text, edFilter) {
    if (!text) return "";
    return String(text).replace(/\[([A-Z]+-[A-Za-z0-9_-]+)\]/g, function (whole, refId) {
      var ref = entriesById[refId];
      if (!ref || !ref.editions) return whole;
      var preferred = (edFilter && edFilter !== "all" && ref.editions[edFilter] && ref.editions[edFilter].label)
        || (ref.editions.reading && ref.editions.reading.label);
      if (!preferred && lookupData && lookupData.paper && lookupData.paper.editions) {
        for (var i = 0; i < lookupData.paper.editions.length; i++) {
          var k = lookupData.paper.editions[i].key;
          if (ref.editions[k] && ref.editions[k].label) {
            preferred = ref.editions[k].label;
            break;
          }
        }
      }
      return preferred || whole;
    });
  }

  function entryDisplaySummary(entry, edFilter) {
    var raw = entry.summary || "";
    if (!raw && entry.parent && entriesById[entry.parent]) {
      raw = entriesById[entry.parent].summary || "";
    }
    return formatSummaryText(raw, edFilter);
  }

  function buildEntryIndex(data) {
    var edKeys = (data && data.paper && data.paper.editions || []).map(function (e) { return e.key; });
    var list = (data && data.entries) || [];
    var indexed = [];
    for (var i = 0; i < list.length; i++) {
      var entry = list[i];
      var eds = entry.editions || {};
      var edMap = {};
      edKeys.forEach(function (edKey) {
        var info = eds[edKey];
        if (!info) return;
        edMap[edKey] = {
          info: info,
          lblNorm: info.label ? normalizeQuery(info.label) : "",
          lblCite: info.label ? canonicalCitation(info.label) : "",
          numNorm: info.number ? normalizeQuery(info.number) : "",
          forms: (info.label || info.number) ? editionExactForms(info) : [],
          sForms: info.section ? sectionForms(info.section) : []
        };
      });
      indexed.push({
        entry: entry,
        orderIdx: i,
        idLower: normalizeQuery(entry.id || ""),
        edMap: edMap,
        hay: normalizeQuery([
          entry.id,
          entry.title || "",
          entry.summary || "",
          entry.kind || "",
          entry.entry_kind || "",
          entry.status || ""
        ].join(" "))
      });
    }
    return indexed;
  }

  function matchIndexedEntry(rec, qNorm, qCite, editionFilter, activeKeys) {
    var entry = rec.entry;
    var edMap = rec.edMap;

    if (editionFilter && editionFilter !== "all" && !edMap[editionFilter]) {
      return null;
    }

    var matchedEditions = [];
    var exactEditions = [];
    var bestLabelLevel = 99;
    var bestSectionLevel = 99;

    for (var k = 0; k < activeKeys.length; k++) {
      var edKey = activeKeys[k];
      var edRec = edMap[edKey];
      if (!edRec) continue;
      var info = edRec.info;
      var level = 99;
      if (edRec.forms.length) {
        var forms = edRec.forms;
        var lblNorm = edRec.lblNorm;
        var lblCite = edRec.lblCite;
        var numNorm = edRec.numNorm;
        if (forms.indexOf(qNorm) !== -1 || forms.indexOf(qCite) !== -1) {
          level = 1;
        } else if (
          qCite.length >= 2 && (
            forms.some(function (f) { return f.indexOf(qCite) === 0 || f.indexOf(qNorm) === 0; }) ||
            (lblCite && lblCite.indexOf(qCite) === 0) ||
            (lblNorm && lblNorm.indexOf(qNorm) === 0) ||
            (numNorm && (numNorm.indexOf(qCite) === 0 || numNorm.indexOf(qNorm) === 0)) ||
            (numNorm && qCite.charAt(0) === "(" && ("(" + numNorm + ")").indexOf(qCite) === 0)
          )
        ) {
          level = 2;
        } else if (
          (lblCite && lblCite.indexOf(qCite) !== -1) ||
          (lblNorm && lblNorm.indexOf(qNorm) !== -1) ||
          (numNorm && qNorm.length >= 2 && numNorm.indexOf(qNorm) !== -1)
        ) {
          level = 3;
        }
      }
      if (level < 99) {
        matchedEditions.push({ edition: edKey, level: level, info: info });
        if (level === 1) exactEditions.push(edKey);
        if (level < bestLabelLevel) bestLabelLevel = level;
      }
      if (edRec.sForms.length) {
        var sForms = edRec.sForms;
        var secLevel = 99;
        if (sForms.indexOf(qNorm) !== -1 || sForms.indexOf(qCite) !== -1) {
          secLevel = 1;
        } else if (qCite.length >= 2 && sForms.some(function (sf) {
          return sf.indexOf(qCite) === 0 || sf.indexOf(qNorm) === 0;
        })) {
          secLevel = 2;
        } else if (sForms.some(function (sf) {
          return sf.indexOf(qCite) !== -1 || sf.indexOf(qNorm) !== -1;
        })) {
          secLevel = 3;
        }
        if (secLevel < 99) {
          if (level === 99) matchedEditions.push({ edition: edKey, level: 4 + secLevel, info: info });
          if (secLevel < bestSectionLevel) bestSectionLevel = secLevel;
        }
      }
    }

    var exactId = rec.idLower === qNorm;
    if (bestLabelLevel === 1) return { entry: entry, tier: 1, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (exactId) return { entry: entry, tier: 2, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (bestLabelLevel === 2) return { entry: entry, tier: 3, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (bestLabelLevel === 3) return { entry: entry, tier: 4, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (bestSectionLevel <= 2) return { entry: entry, tier: 5, matchedEditions: matchedEditions, exactEditions: exactEditions };

    if (bestSectionLevel === 3 || rec.hay.indexOf(qNorm) !== -1 || rec.hay.indexOf(qCite) !== -1) {
      return { entry: entry, tier: 6, matchedEditions: matchedEditions, exactEditions: exactEditions };
    }
    return null;
  }

  function isDuplicatePassageOfItem(passageHit, itemHits) {
    if (passageHit.entry.entry_kind !== "passage") return false;
    var sameAs = passageHit.entry.same_as;
    var pr = passageHit.entry.editions && passageHit.entry.editions.reading;
    return itemHits.some(function (ih) {
      if (ih.entry.entry_kind !== "item") return false;
      if (sameAs && ih.entry.id === sameAs) return true;
      if (!pr || !pr.label || !pr.anchor) return false;
      var ir = ih.entry.editions && ih.entry.editions.reading;
      return Boolean(ir && ir.label === pr.label && ir.anchor === pr.anchor);
    });
  }

  function runSearch(rawQuery, editionFilter) {
    if (!lookupData) return { hits: [], allHits: [], collisionKind: null, exactCount: 0 };
    var qNorm = normalizeQuery(rawQuery);
    if (!qNorm) return { hits: [], allHits: [], collisionKind: null, exactCount: 0 };
    var qCite = canonicalCitation(rawQuery);
    var editionKeys = lookupData.paper.editions.map(function (e) { return e.key; });
    var activeKeys = editionFilter && editionFilter !== "all" ? [editionFilter] : editionKeys;
    var hits = [];
    for (var i = 0; i < entryIndex.length; i++) {
      var m = matchIndexedEntry(entryIndex[i], qNorm, qCite, editionFilter, activeKeys);
      if (m) {
        m.orderIdx = entryIndex[i].orderIdx;
        hits.push(m);
      }
    }
    hits.sort(function (a, b) {
      if (a.tier !== b.tier) return a.tier - b.tier;
      if (a.tier === 5) {
        var rankSec = function (h) {
          var hasNumLabel = h.matchedEditions.some(function (me) { return Boolean(me.info && me.info.label); });
          if (hasNumLabel) return 0;
          if (h.entry.entry_kind === "passage") return 1;
          return 2;
        };
        var ra = rankSec(a);
        var rb = rankSec(b);
        if (ra !== rb) return ra - rb;
      }
      return a.orderIdx - b.orderIdx;
    });

    var exactHits = hits.filter(function (h) { return h.tier === 1 && h.exactEditions.length > 0; });
    if (exactHits.length >= 2) {
      var exactItems = exactHits.filter(function (h) { return h.entry.entry_kind === "item"; });
      if (exactItems.length > 0) {
        exactHits = exactHits.filter(function (h) { return !isDuplicatePassageOfItem(h, exactItems); });
      }
    }

    var collisionKind = null;
    if (exactHits.length >= 2) {
      var roots = [];
      exactHits.forEach(function (h) {
        var r = h.entry.parent || h.entry.id;
        if (roots.indexOf(r) === -1) roots.push(r);
      });
      if (roots.length >= 2) {
        var commonEditions = exactHits[0].exactEditions.filter(function (ed) {
          return exactHits.every(function (h) { return h.exactEditions.indexOf(ed) !== -1; });
        });
        var edSets = {};
        exactHits.forEach(function (h) {
          edSets[h.exactEditions.slice().sort().join(",")] = true;
        });
        collisionKind = (commonEditions.length === 0 && Object.keys(edSets).length >= 2)
          ? "cross-edition"
          : "multi-statement";
      }
    }

    var displayHits = hits;
    if (exactHits.length > 0) {
      displayHits = exactHits;
    } else if (hits.length > 0 && hits[0].tier === 2) {
      displayHits = hits.filter(function (h) { return h.tier === 2; });
    }
    return { hits: displayHits, allHits: hits, collisionKind: collisionKind, exactCount: exactHits.length };
  }

  function copyLinkToClipboard(relHref, btn) {
    var resolved = relHref;
    try {
      resolved = new URL(relHref, window.location.href).href;
    } catch (e) {}

    function markCopied() {
      var orig = btn.getAttribute("data-orig-label") || btn.textContent;
      btn.setAttribute("data-orig-label", orig);
      btn.textContent = "Copied";
      btn.setAttribute("data-copied", "1");
      announce("Copied release-pinned link " + resolved);
      window.setTimeout(function () {
        btn.textContent = orig;
        btn.removeAttribute("data-copied");
      }, 1600);
    }

    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function" && window.isSecureContext) {
      navigator.clipboard.writeText(resolved).then(markCopied).catch(fallbackCopy);
    } else {
      fallbackCopy();
    }

    function fallbackCopy() {
      var ta = document.createElement("textarea");
      ta.value = resolved;
      ta.setAttribute("readonly", "");
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand("copy"); } catch (e) {}
      document.body.removeChild(ta);
      markCopied();
    }
  }

  function syncUrlState() {
    if (!queryInput || !editionSelect || !window.history || typeof window.history.replaceState !== "function") return;
    var q = queryInput.value.trim();
    var ed = editionSelect.value || "all";
    var params = new URLSearchParams(window.location.search || "");
    if (isGlobalMode && !isSinglePaper) {
      if (activeSlug) params.set("paper", activeSlug);
      else params.delete("paper");
    }
    if (q && (!defaultQuery || q !== defaultQuery || (isGlobalMode && !isSinglePaper))) params.set("q", q);
    else params.delete("q");
    if (ed && ed !== "all") params.set("edition", ed);
    else params.delete("edition");
    var qs = params.toString();
    var next = window.location.pathname + (qs ? "?" + qs : "") + (window.location.hash || "");
    try {
      window.history.replaceState({ rpPaper: activeSlug, rpQuery: q, rpEdition: ed }, "", next);
    } catch (e) {}
  }

  function saveReturnState(entryId) {
    if (!returnStorageKey || !queryInput || !editionSelect) return;
    try {
      window.sessionStorage.setItem(
        returnStorageKey,
        JSON.stringify({
          q: queryInput.value.trim(),
          edition: editionSelect.value || "all",
          id: entryId || "",
          pendingReturn: true
        })
      );
    } catch (e) {}
  }

  function clearReturnState() {
    if (!returnStorageKey) return;
    try {
      window.sessionStorage.removeItem(returnStorageKey);
    } catch (e) {}
  }

  function applyStateFromUrlOrReturn() {
    if (!lookupData || !queryInput || !editionSelect) return;
    var validEditions = lookupData.paper.editions.map(function (e) { return e.key; });
    var params = new URLSearchParams(window.location.search || "");
    var urlQ = params.get("q");
    var urlEd = params.get("edition");

    if (urlQ !== null || urlEd !== null) {
      if (urlQ !== null) queryInput.value = urlQ;
      if (urlEd && validEditions.indexOf(urlEd) !== -1) editionSelect.value = urlEd;
      else editionSelect.value = "all";
      clearReturnState();
      return;
    }

    if (!isGlobalMode && window.location.hash === "#find" && returnStorageKey) {
      try {
        var raw = window.sessionStorage.getItem(returnStorageKey);
        if (raw) {
          var saved = JSON.parse(raw);
          if (saved && saved.pendingReturn) {
            if (typeof saved.q === "string" && saved.q) queryInput.value = saved.q;
            if (saved.edition && (saved.edition === "all" || validEditions.indexOf(saved.edition) !== -1)) {
              editionSelect.value = saved.edition;
            }
            clearReturnState();
            syncUrlState();
            return;
          }
        }
      } catch (e) {}
    } else {
      clearReturnState();
    }
  }

  function renderHits() {
    if (!hitsEl || !queryInput || !editionSelect) return;
    if (!lookupData) return;
    var rawQuery = queryInput.value.trim();
    var edFilter = editionSelect.value || "all";

    if (!rawQuery) {
      hitsEl.innerHTML = '<p class="empty-msg">Enter a printed label, number, section, or ID' +
        (isGlobalMode ? ", or try an example above." : ".") + "</p>";
      return;
    }

    var res = runSearch(rawQuery, edFilter);
    if (!res.hits.length) {
      var edName = "this edition";
      lookupData.paper.editions.forEach(function (e) {
        if (e.key === edFilter) edName = e.name;
      });
      var htmlOut = '<p class="empty-msg">No matching label in ' + esc(edName) + ".";
      if (edFilter !== "all") {
        var allRes = runSearch(rawQuery, "all");
        if (allRes.hits.length) {
          var foundEdNames = [];
          lookupData.paper.editions.forEach(function (em) {
            var present = allRes.hits.some(function (h) {
              return h.matchedEditions.some(function (me) { return me.edition === em.key; })
                || Boolean(h.entry.editions && h.entry.editions[em.key]);
            });
            if (present && em.key !== edFilter && foundEdNames.indexOf(em.name) === -1) {
              foundEdNames.push(em.name);
            }
          });
          if (foundEdNames.length) {
            htmlOut += " Found in " + esc(foundEdNames.join(" and ")) + ".";
          }
        }
        htmlOut += ' <button type="button" class="inline-action" data-reset-edition="1">Search all editions</button>';
      } else {
        htmlOut += " Try a shorter reference, section number, or permanent ID.";
      }
      htmlOut += "</p>";
      hitsEl.innerHTML = htmlOut;
      return;
    }

    var parts = [];
    if (res.collisionKind === "cross-edition") {
      parts.push(
        '<div class="collision-note" role="status"><strong>Different claims share \u201c' + esc(rawQuery) +
        '\u201d across editions.</strong> Check the edition label below or select your edition above.</div>'
      );
    } else if (res.collisionKind === "multi-statement") {
      parts.push(
        '<div class="collision-note" role="status"><strong>Multiple formalization records share \u201c' + esc(rawQuery) +
        '\u201d.</strong> Choose the entry below.</div>'
      );
    }

    var assetPrefix = currentAssetPrefix();
    var readerBase = assetPrefix + lookupData.paper.reader_url;
    var releaseVer = lookupData.paper.release_version || "";
    var edMetaList = lookupData.paper.editions;
    var maxShown = showAllLimit ? res.hits.length : Math.max(6, res.exactCount);
    var shown = res.hits.slice(0, maxShown);

    shown.forEach(function (hit) {
      var e = hit.entry;
      var matchedSet = {};
      if (hit.tier === 1 && hit.exactEditions && hit.exactEditions.length) {
        hit.exactEditions.forEach(function (ek) { matchedSet[ek] = true; });
      } else {
        hit.matchedEditions.forEach(function (me) {
          if (hit.tier >= 5 || me.level <= 3) matchedSet[me.edition] = true;
        });
      }
      var primaryLabel = "";
      edMetaList.forEach(function (em) {
        if (!primaryLabel && e.editions && e.editions[em.key] && e.editions[em.key].label) {
          primaryLabel = e.editions[em.key].label;
        }
      });
      var heading = e.title || primaryLabel || e.id;
      var st = statusDisplay(e);
      var statusBadge = st.label
        ? '<span class="hit-status' + (st.muted ? " hit-status--muted" : "") + '">' + esc(st.label) + "</span>"
        : "";

      var summaryText = entryDisplaySummary(e, edFilter);
      var showSummary = Boolean(
        summaryText &&
        summaryText !== heading &&
        (!e.title || res.collisionKind || e.entry_kind === "passage" || e.status === "excluded" || e.status === "not-separate" || e.status === "assumption")
      );
      var summaryHtml = showSummary
        ? '<span class="where hit-summary">' + esc(summaryText) + "</span>"
        : "";

      var locLines = [];
      var auxLinks = [];
      var readingLoc = e.editions && e.editions.reading;
      if (readingLoc && readingLoc.anchor) {
        auxLinks.push(
          '<a class="inline-action" href="' + esc(readerBase + "#" + encodeURIComponent(readingLoc.anchor)) +
          '" data-passage-link="1" data-hit-id="' + esc(e.id) + '">Printed passage</a>'
        );
      }

      edMetaList.forEach(function (em) {
        var loc = e.editions && e.editions[em.key];
        if (!loc) return;
        var place = loc.label || formatSectionLabel(loc.section);
        var chunks = [em.name];
        if (place) chunks.push(place);
        if (loc.page) chunks.push("p. " + loc.page);
        var cls = "where" + (matchedSet[em.key] ? " where--matched" : "");
        locLines.push('<span class="' + cls + '">' + esc(chunks.join(" \u00b7 ")) + "</span>");
        if (em.pdf && loc.page) {
          auxLinks.push(
            '<a class="inline-action" href="' + esc(assetPrefix + em.pdf + "#page=" + loc.page) +
            '" title="' + esc(em.name + " PDF, page " + loc.page) + '">' +
            esc(editionShortPdfName(em) + " p. " + loc.page) + "</a>"
          );
        }
      });

      var readerHref = readerBase + "#lean-" + encodeURIComponent(e.id);
      var copyLabel = releaseVer ? "Copy link (" + releaseVer + ")" : "Copy link";
      auxLinks.push(
        '<button type="button" class="inline-action" data-copy-link="' + esc(readerHref) +
        '" data-copy-id="' + esc(e.id) + '">' + esc(copyLabel) + "</button>"
      );

      var actionLabel = e.entry_kind === "passage" ? "Open passage in reader \u2197" : "Open in reader \u2197";
      parts.push(
        '<div class="hit-item">' +
        '<a class="hit" href="' + esc(readerHref) + '" data-hit-id="' + esc(e.id) + '">' +
        "<strong>" + esc(heading) + "</strong>" +
        statusBadge +
        summaryHtml +
        locLines.join("") +
        '<span class="go">' + actionLabel + ' &nbsp; <span class="code" style="display:inline">' + esc(e.id) + "</span></span>" +
        "</a>" +
        '<div class="hit-links">' +
        auxLinks.join("") +
        "</div>" +
        "</div>"
      );
    });

    if (res.hits.length > shown.length) {
      parts.push(
        "<small>Showing " + shown.length + " of " + res.hits.length +
        ' entries. <button type="button" class="inline-action" data-show-all="1">Show all</button></small>'
      );
    }

    hitsEl.innerHTML = parts.join("");
  }

  function updateRouteHighlight(activeRoute) {
    document.querySelectorAll("[data-route]").forEach(function (el) {
      if (el.getAttribute("data-route") === activeRoute) el.setAttribute("aria-current", "page");
      else el.removeAttribute("aria-current");
    });
  }

  function focusFindPanel() {
    if (findNavLink) updateRouteHighlight("find");
    lookupPanel.scrollIntoView({ block: "center" });
    if (!pickerOpen && queryInput && !queryInput.disabled && window.matchMedia && window.matchMedia("(pointer: fine)").matches) {
      queryInput.focus({ preventScroll: true });
      queryInput.select();
    }
  }

  function focusFindIfRequested() {
    if (isGlobalMode) {
      if (findNavLink) updateRouteHighlight("find");
      return;
    }
    if (window.location.hash === "#find") {
      focusFindPanel();
    } else if (paperSlug) {
      updateRouteHighlight(paperSlug);
    }
  }

  // --- Accessible wrapping paper picker (combobox + listbox) ---
  var pickerOpen = false;
  var pickerActiveIdx = -1;

  function setPickerVisualState(slug) {
    if (!paperSelect) return;
    if (typeof paperSelect.setAttribute === "function") {
      paperSelect.setAttribute("data-value", slug || "");
    }
    paperSelect.value = slug || "";
    if (!pickerList || !optionEls.length) return;
    var chosenTitle = "";
    optionEls.forEach(function (opt) {
      var val = opt.getAttribute("data-value") || "";
      var selected = Boolean(slug && val === slug);
      opt.setAttribute("aria-selected", selected ? "true" : "false");
      if (selected) chosenTitle = (opt.textContent || "").trim();
    });
    if (pickerValueEl) {
      pickerValueEl.textContent = chosenTitle || "Choose a paper\u2026";
    }
    if (paperSelect.classList) {
      if (chosenTitle) paperSelect.classList.remove("is-placeholder");
      else paperSelect.classList.add("is-placeholder");
    }
  }

  function setActiveOption(idx) {
    if (!optionEls.length) return;
    pickerActiveIdx = Math.max(0, Math.min(optionEls.length - 1, idx));
    optionEls.forEach(function (opt, i) {
      if (opt.classList) {
        if (i === pickerActiveIdx) opt.classList.add("is-active");
        else opt.classList.remove("is-active");
      }
    });
    var activeOpt = optionEls[pickerActiveIdx];
    if (activeOpt && paperSelect) {
      if (activeOpt.id) paperSelect.setAttribute("aria-activedescendant", activeOpt.id);
      if (pickerList && typeof activeOpt.offsetTop === "number") {
        var optTop = activeOpt.offsetTop;
        var optBottom = optTop + (activeOpt.offsetHeight || 0);
        if (optTop < pickerList.scrollTop) pickerList.scrollTop = optTop;
        else if (optBottom > pickerList.scrollTop + pickerList.clientHeight) {
          pickerList.scrollTop = optBottom - pickerList.clientHeight;
        }
      }
      if (typeof activeOpt.getBoundingClientRect === "function" && typeof window.scrollBy === "function") {
        var rect = activeOpt.getBoundingClientRect();
        var vh = window.innerHeight || (document.documentElement && document.documentElement.clientHeight) || 0;
        if (vh > 0 && rect.height > 0) {
          var topSafe = 8;
          if (rail && typeof rail.getBoundingClientRect === "function" && typeof window.getComputedStyle === "function") {
            var railStyle = window.getComputedStyle(rail);
            if (railStyle && (railStyle.position === "sticky" || railStyle.position === "fixed")) {
              var railRect = rail.getBoundingClientRect();
              if (railRect.width >= (window.innerWidth || 0) - 2 && railRect.bottom > topSafe && railRect.bottom < vh * 0.5) {
                topSafe = Math.ceil(railRect.bottom) + 8;
              }
            }
          }
          var bottomSafe = vh - 8;
          if (rect.bottom > bottomSafe) {
            window.scrollBy(0, Math.ceil(rect.bottom - bottomSafe));
          } else if (rect.top < topSafe) {
            window.scrollBy(0, Math.floor(rect.top - topSafe));
          }
        }
      }
    }
  }

  function openPicker(preferredIdx) {
    if (!paperSelect || !pickerList || !optionEls.length) return;
    pickerOpen = true;
    pickerList.hidden = false;
    paperSelect.setAttribute("aria-expanded", "true");
    var idx = preferredIdx;
    if (idx === undefined || idx === null || idx < 0) {
      idx = 0;
      for (var i = 0; i < optionEls.length; i++) {
        if (optionEls[i].getAttribute("data-value") === activeSlug) {
          idx = i;
          break;
        }
      }
    }
    setActiveOption(idx);
  }

  function closePicker(restoreFocus) {
    if (!paperSelect || !pickerList) return;
    pickerOpen = false;
    pickerList.hidden = true;
    paperSelect.setAttribute("aria-expanded", "false");
    paperSelect.removeAttribute("aria-activedescendant");
    optionEls.forEach(function (opt) {
      if (opt.classList) opt.classList.remove("is-active");
    });
    if (restoreFocus && typeof paperSelect.focus === "function") {
      paperSelect.focus();
    }
  }

  function commitPaperSelection(slug) {
    if (!slug) return;
    if (isGlobalMode) {
      selectGlobalPaper(slug, { focusQuery: true, syncUrl: true });
    } else if (slug !== paperSlug) {
      window.location.href = "../" + encodeURIComponent(slug) + "/#find";
    }
  }

  if (paperSelect && pickerList && optionEls.length) {
    setPickerVisualState(activeSlug);

    paperSelect.addEventListener("click", function () {
      if (pickerOpen) closePicker(false);
      else openPicker();
    });

    paperSelect.addEventListener("keydown", function (ev) {
      var k = ev.key;
      if (!pickerOpen) {
        if (k === "ArrowDown" || k === "Enter" || k === " " || k === "Spacebar") {
          ev.preventDefault();
          openPicker();
        } else if (k === "ArrowUp") {
          ev.preventDefault();
          openPicker(optionEls.length - 1);
        }
        return;
      }
      if (k === "ArrowDown") {
        ev.preventDefault();
        setActiveOption(pickerActiveIdx + 1);
      } else if (k === "ArrowUp") {
        ev.preventDefault();
        setActiveOption(pickerActiveIdx - 1);
      } else if (k === "Home") {
        ev.preventDefault();
        setActiveOption(0);
      } else if (k === "End") {
        ev.preventDefault();
        setActiveOption(optionEls.length - 1);
      } else if (k === "Enter" || k === " " || k === "Spacebar") {
        ev.preventDefault();
        var chosen = optionEls[pickerActiveIdx];
        closePicker(true);
        if (chosen) commitPaperSelection(chosen.getAttribute("data-value") || "");
      } else if (k === "Escape") {
        ev.preventDefault();
        closePicker(true);
      } else if (k === "Tab") {
        closePicker(false);
      }
    });

    pickerList.addEventListener("click", function (ev) {
      var opt = ev.target && typeof ev.target.closest === "function"
        ? ev.target.closest('[role="option"]')
        : null;
      if (!opt) return;
      var slug = opt.getAttribute("data-value") || "";
      closePicker(true);
      commitPaperSelection(slug);
    });

    document.addEventListener("click", function (ev) {
      if (!pickerOpen) return;
      var container = paperSelect.parentNode;
      if (container && typeof container.contains === "function" && !container.contains(ev.target)) {
        closePicker(false);
      }
    });

    document.addEventListener("keydown", function (ev) {
      if (ev.key === "Escape" && pickerOpen) {
        ev.preventDefault();
        closePicker(true);
      }
    });
  } else if (paperSelect) {
    // Fallback for native <select> mocks (e.g. pure-JS VM lookup tests).
    paperSelect.addEventListener("change", function () {
      var slug = paperSelect.value;
      if (slug && slug !== paperSlug) {
        window.location.href = "../" + encodeURIComponent(slug) + "/#find";
      }
    });
  }

  var lastPendingOpts = null;

  function applyLoadedData(slug, data, opts) {
    if (isGlobalMode && slug !== activeSlug) return;
    opts = opts || {};
    inFlightSlug = "";
    loadFailed = false;
    var hadUserEdit = userEditedDuringLoad;
    var savedUserEd = hadUserEdit && editionSelect ? editionSelect.value : "";
    var savedUserQ = hadUserEdit && queryInput ? queryInput.value : "";
    var cached = lookupCache[slug];
    if (!cached) {
      var byId = {};
      (data.entries || []).forEach(function (entry) {
        byId[entry.id] = entry;
      });
      cached = {
        data: data,
        entriesById: byId,
        entryIndex: buildEntryIndex(data)
      };
      lookupCache[slug] = cached;
    }
    lookupData = cached.data;
    entriesById = cached.entriesById;
    entryIndex = cached.entryIndex;

    if (isGlobalMode && editionSelect) {
      var edHtml = '<option value="all">All editions</option>';
      (lookupData.paper.editions || []).forEach(function (em) {
        edHtml += '<option value="' + esc(em.key) + '">' + esc(em.name) + "</option>";
      });
      editionSelect.innerHTML = edHtml;
      editionSelect.disabled = false;
    }

    if (isGlobalMode && queryInput) {
      queryInput.disabled = false;
      var meta = paperMetaBySlug[slug];
      var exs = (meta && meta.examples) || [];
      if (!isSinglePaper || exs.length) {
        if (exs.length) queryInput.placeholder = "e.g. " + exs[0];
        else queryInput.placeholder = "e.g. Theorem 1.1";
        if (examplesEl) {
          if (exs.length) {
            examplesEl.innerHTML = "Try " + exs.map(function (ex) {
              return '<button type="button" data-example="' + esc(ex) + '">' + esc(ex) + "</button>";
            }).join("");
            examplesEl.hidden = false;
          } else {
            examplesEl.innerHTML = "";
            examplesEl.hidden = true;
          }
        }
      }
    }

    if (isGlobalMode && paperLinkEl) {
      paperLinkEl.innerHTML = renderOverviewLinkHtml(slug);
      paperLinkEl.hidden = false;
    }

    var validEds = (lookupData.paper.editions || []).map(function (e) { return e.key; });
    if (hadUserEdit) {
      if (editionSelect) {
        editionSelect.value = savedUserEd && validEds.indexOf(savedUserEd) !== -1 ? savedUserEd : "all";
      }
      if (queryInput) {
        queryInput.value = savedUserQ;
      }
      userEditedDuringLoad = false;
      clearReturnState();
    } else if (opts.useUrlOrReturn) {
      applyStateFromUrlOrReturn();
    } else {
      if (editionSelect) {
        editionSelect.value = opts.initialEdition && validEds.indexOf(opts.initialEdition) !== -1
          ? opts.initialEdition
          : "all";
      }
      if (queryInput && opts.initialQuery !== undefined) {
        queryInput.value = opts.initialQuery;
      }
    }

    showAllLimit = false;
    if (opts.syncUrl || hadUserEdit) syncUrlState();
    renderHits();
    focusFindIfRequested();
    var activeEl = document.activeElement;
    var safeToFocusQuery = Boolean(
      opts.focusQuery &&
      queryInput &&
      !queryInput.disabled &&
      !pickerOpen &&
      (!activeEl || activeEl === document.body || activeEl === paperSelect || activeEl === queryInput)
    );
    if (safeToFocusQuery && window.matchMedia && window.matchMedia("(pointer: fine)").matches) {
      queryInput.focus({ preventScroll: true });
    }
    if (opts.announceSelection) {
      var chosenName = getPaperTitle(slug);
      announce("Selected " + chosenName + ". Ready to search.");
    }
  }

  function resetGlobalNoPaper() {
    activeSlug = "";
    inFlightSlug = "";
    loadFailed = false;
    userEditedDuringLoad = false;
    lookupData = null;
    entriesById = {};
    entryIndex = [];
    returnStorageKey = "";
    lookupPanel.setAttribute("data-paper", "");
    setPickerVisualState("");
    if (editionSelect) {
      editionSelect.innerHTML = '<option value="all">All editions</option>';
      editionSelect.value = "all";
      editionSelect.disabled = true;
    }
    if (queryInput) {
      queryInput.value = "";
      queryInput.placeholder = "Choose a paper above first";
      queryInput.disabled = true;
    }
    if (examplesEl) {
      examplesEl.innerHTML = "";
      examplesEl.hidden = true;
    }
    if (paperLinkEl) {
      paperLinkEl.innerHTML = "";
      paperLinkEl.hidden = true;
    }
    if (hitsEl && optionEls.length) {
      var itemsHtml = optionEls.map(function (opt) {
        var s = opt.getAttribute("data-value") || "";
        var t = (opt.textContent || "").trim();
        return '<li><button type="button" class="paper-choice-btn" data-choose-paper="' + esc(s) + '">' + esc(t) + "</button></li>";
      }).join("");
      hitsEl.innerHTML =
        '<div class="paper-choices" id="paper-choices">' +
        '<p class="empty-msg">Choose a paper to search its editions, printed references, and Lean records:</p>' +
        '<ul class="paper-choice-list">' + itemsHtml + "</ul>" +
        "</div>";
    }
  }

  function renderGlobalLoadFailure(slug) {
    if (paperLinkEl) {
      paperLinkEl.innerHTML = renderOverviewLinkHtml(slug);
      paperLinkEl.hidden = false;
    }
    if (queryInput && !isSinglePaper) {
      queryInput.placeholder = "Lookup unavailable \u2014 retry below";
    }
    if (hitsEl) {
      var pendingQ = isSinglePaper && userEditedDuringLoad && queryInput ? queryInput.value.trim() : "";
      var lead = pendingQ
        ? "Unable to load lookup index for \u201c" + esc(pendingQ) + "\u201d. "
        : "Unable to load lookup index. ";
      hitsEl.innerHTML =
        '<p class="empty-msg">' + lead +
        '<button type="button" class="inline-action" data-retry-paper="' + esc(slug) + '">Retry</button> ' +
        'or <a class="inline-action" href="../' + esc(encodeURIComponent(slug)) + '/#find">open the paper overview</a>.</p>';
    }
    announce("Unable to load lookup index. Select Retry or open the paper overview.");
  }

  function renderPaperLoadFailure() {
    if (!hitsEl) return;
    var currentQ = queryInput ? queryInput.value.trim() : "";
    var currentEd = editionSelect ? (editionSelect.value || "all") : "all";
    var differs = Boolean(
      userEditedDuringLoad ||
      (defaultQuery && currentQ !== defaultQuery) ||
      currentEd !== "all"
    );
    var lead = differs
      ? "Unable to load lookup index for \u201c" + esc(currentQ || "your query") + "\u201d. "
      : "Unable to load full lookup index. ";
    var retryHtml =
      '<p class="empty-msg" role="status">' + lead +
      '<button type="button" class="inline-action" data-retry-paper="' + esc(paperSlug) + '">Retry</button></p>';
    var fallbackHtml = staticFallbackHitsHtml
      ? '<div class="static-fallback" data-static-fallback="1">' +
        '<p class="empty-msg">Default entry (' + esc(defaultQuery || "static preview") + ', available offline):</p>' +
        staticFallbackHitsHtml +
        "</div>"
      : "";
    hitsEl.innerHTML = retryHtml + fallbackHtml;
    announce("Unable to load lookup index. Select Retry to search.");
  }

  function loadPaperLookup(opts) {
    opts = opts || {};
    if (!opts.forceRetry && inFlightSlug === paperSlug) return;
    var fetchToken = ++activeFetchToken;
    inFlightSlug = paperSlug;
    loadFailed = false;
    if (opts.forceRetry && hitsEl) {
      hitsEl.innerHTML = '<p class="empty-msg">Loading lookup index\u2026</p>';
    }
    window.fetch("lookup.json", { cache: "no-cache" })
      .then(function (resp) {
        if (!resp.ok) throw new Error("HTTP " + resp.status);
        return resp.json();
      })
      .then(function (data) {
        if (fetchToken !== activeFetchToken) return;
        applyLoadedData(paperSlug, data, {
          useUrlOrReturn: true,
          focusQuery: Boolean(opts.focusQuery),
          announceSelection: false
        });
      })
      .catch(function () {
        if (fetchToken !== activeFetchToken) return;
        inFlightSlug = "";
        loadFailed = true;
        renderPaperLoadFailure();
      });
  }

  function selectGlobalPaper(slug, opts) {
    opts = opts || {};
    if (!slug) {
      lastPendingOpts = null;
      resetGlobalNoPaper();
      return;
    }
    if (!opts.forceRetry && inFlightSlug === slug && activeSlug === slug) {
      return;
    }
    activeSlug = slug;
    returnStorageKey = "rp-lookup:" + slug;
    lookupPanel.setAttribute("data-paper", slug);
    setPickerVisualState(slug);
    var initQ = opts.initialQuery !== undefined ? opts.initialQuery : "";
    var fetchToken = ++activeFetchToken;
    lastPendingOpts = {
      initialEdition: opts.initialEdition,
      initialQuery: initQ,
      useUrlOrReturn: Boolean(opts.useUrlOrReturn),
      syncUrl: Boolean(opts.syncUrl),
      focusQuery: Boolean(opts.focusQuery),
      announceSelection: Boolean(opts.announceSelection !== false)
    };

    if (lookupCache[slug]) {
      inFlightSlug = "";
      loadFailed = false;
      if (!isSinglePaper) userEditedDuringLoad = false;
      applyLoadedData(slug, lookupCache[slug].data, lastPendingOpts);
      return;
    }

    // Clear previous paper's index & controls immediately so a delayed uncached
    // switch can never search stale data or expose stale examples/overview links.
    inFlightSlug = slug;
    loadFailed = false;
    lookupData = null;
    entriesById = {};
    entryIndex = [];
    showAllLimit = false;
    if (!isSinglePaper) {
      userEditedDuringLoad = false;
      if (editionSelect) {
        editionSelect.innerHTML = '<option value="all">All editions</option>';
        editionSelect.value = "all";
        editionSelect.disabled = true;
      }
      if (queryInput) {
        queryInput.value = initQ;
        queryInput.placeholder = "Loading lookup index\u2026";
        queryInput.disabled = true;
      }
      if (examplesEl) {
        examplesEl.innerHTML = "";
        examplesEl.hidden = true;
      }
      if (paperLinkEl) {
        paperLinkEl.innerHTML = "";
        paperLinkEl.hidden = true;
      }
      if (opts.syncUrl) syncUrlState();
      if (hitsEl) {
        hitsEl.innerHTML = '<p class="empty-msg">Loading lookup index\u2026</p>';
      }
    } else if (opts.forceRetry && hitsEl) {
      hitsEl.innerHTML = '<p class="empty-msg">Loading lookup index\u2026</p>';
    }

    window.fetch("../" + encodeURIComponent(slug) + "/lookup.json", { cache: "no-cache" })
      .then(function (resp) {
        if (!resp.ok) throw new Error("HTTP " + resp.status);
        return resp.json();
      })
      .then(function (data) {
        if (fetchToken !== activeFetchToken || slug !== activeSlug) return;
        applyLoadedData(slug, data, {
          initialEdition: opts.initialEdition,
          initialQuery: initQ,
          useUrlOrReturn: Boolean(opts.useUrlOrReturn),
          syncUrl: Boolean(opts.syncUrl),
          focusQuery: Boolean(opts.focusQuery),
          announceSelection: Boolean(opts.announceSelection !== false)
        });
      })
      .catch(function () {
        if (fetchToken !== activeFetchToken || slug !== activeSlug) return;
        inFlightSlug = "";
        loadFailed = true;
        renderGlobalLoadFailure(slug);
      });
  }

  function handlePendingControlEdit() {
    if (!lookupData) {
      userEditedDuringLoad = true;
      clearReturnState();
      if (inFlightSlug && inFlightSlug === activeSlug && hitsEl) {
        hitsEl.innerHTML = '<p class="empty-msg">Loading lookup index\u2026</p>';
      } else if (loadFailed && !isGlobalMode) {
        renderPaperLoadFailure();
      } else if (loadFailed && isGlobalMode && isSinglePaper) {
        renderGlobalLoadFailure(activeSlug);
      }
      return true;
    }
    return false;
  }

  if (editionSelect) {
    editionSelect.addEventListener("change", function () {
      showAllLimit = false;
      syncUrlState();
      if (!handlePendingControlEdit()) renderHits();
    });
  }

  if (queryInput) {
    queryInput.addEventListener("input", function () {
      showAllLimit = false;
      syncUrlState();
      if (!handlePendingControlEdit()) renderHits();
    });
  }

  document.addEventListener("click", function (ev) {
    var findAnchor = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest('a[href="#find"]')
      : null;
    if (findAnchor) {
      if (window.location.hash === "#find") {
        ev.preventDefault();
        focusFindPanel();
      }
    }
  });

  lookupPanel.addEventListener("click", function (ev) {
    var chooseBtn = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest("[data-choose-paper]")
      : null;
    if (chooseBtn) {
      ev.preventDefault();
      var chosenSlug = chooseBtn.getAttribute("data-choose-paper") || "";
      if (chosenSlug) selectGlobalPaper(chosenSlug, { focusQuery: true, syncUrl: true });
      return;
    }
    var copyBtn = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest("[data-copy-link]")
      : null;
    if (copyBtn) {
      ev.preventDefault();
      copyLinkToClipboard(copyBtn.getAttribute("data-copy-link") || "", copyBtn);
      return;
    }
    var hitAnchor = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest("a.hit, a[data-passage-link]")
      : null;
    if (hitAnchor) {
      syncUrlState();
      saveReturnState(hitAnchor.getAttribute("data-hit-id") || "");
      return;
    }
    var retryBtn = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest("[data-retry-paper]")
      : null;
    if (retryBtn) {
      ev.preventDefault();
      if (!isGlobalMode) {
        loadPaperLookup({ forceRetry: true, focusQuery: true });
        return;
      }
      var retrySlug = retryBtn.getAttribute("data-retry-paper") || activeSlug;
      if (retrySlug) {
        var rOpts = lastPendingOpts || { focusQuery: true, syncUrl: true };
        selectGlobalPaper(retrySlug, {
          initialEdition: rOpts.initialEdition,
          initialQuery: rOpts.initialQuery !== undefined ? rOpts.initialQuery : "",
          useUrlOrReturn: false,
          syncUrl: Boolean(rOpts.syncUrl),
          focusQuery: true,
          announceSelection: true,
          forceRetry: true
        });
      }
      return;
    }
    var exBtn = ev.target && typeof ev.target.closest === "function"
      ? ev.target.closest("[data-example]")
      : null;
    if (exBtn && queryInput && editionSelect && !queryInput.disabled && (lookupData || isSinglePaper || !isGlobalMode)) {
      editionSelect.value = "all";
      queryInput.value = exBtn.getAttribute("data-example") || "";
      showAllLimit = false;
      syncUrlState();
      if (!handlePendingControlEdit()) renderHits();
      queryInput.focus();
      return;
    }
    if (ev.target && typeof ev.target.closest === "function" && ev.target.closest("[data-reset-edition]") && editionSelect) {
      editionSelect.value = "all";
      showAllLimit = false;
      syncUrlState();
      renderHits();
      if (queryInput) queryInput.focus();
      return;
    }
    if (ev.target && typeof ev.target.closest === "function" && ev.target.closest("[data-show-all]")) {
      showAllLimit = true;
      renderHits();
    }
  });

  function restoreGlobalFromUrl() {
    var params = new URLSearchParams(window.location.search || "");
    var urlPaper = params.get("paper") || "";
    var urlEd = params.get("edition") || "all";
    var urlQ = params.get("q");
    if (isSinglePaper && paperSlug) {
      selectGlobalPaper(paperSlug, {
        initialEdition: urlEd,
        initialQuery: urlQ !== null ? urlQ : defaultQuery,
        focusQuery: false,
        syncUrl: false,
        announceSelection: false
      });
    } else if (urlPaper && paperMetaBySlug[urlPaper]) {
      selectGlobalPaper(urlPaper, {
        initialEdition: urlEd,
        initialQuery: urlQ !== null ? urlQ : "",
        focusQuery: false,
        syncUrl: false,
        announceSelection: false
      });
    } else {
      resetGlobalNoPaper();
      focusFindIfRequested();
    }
  }

  window.addEventListener("hashchange", focusFindIfRequested);
  window.addEventListener("popstate", function () {
    if (isGlobalMode) {
      restoreGlobalFromUrl();
      return;
    }
    if (lookupData) {
      applyStateFromUrlOrReturn();
      renderHits();
      focusFindIfRequested();
    }
  });
  window.addEventListener("pageshow", function (ev) {
    if (ev && ev.persisted === false) return;
    if (isGlobalMode) {
      restoreGlobalFromUrl();
      return;
    }
    if (paperSelect && paperSlug) {
      setPickerVisualState(paperSlug);
    }
    if (lookupData) {
      applyStateFromUrlOrReturn();
      renderHits();
      focusFindIfRequested();
    }
  });

  if (isGlobalMode) {
    restoreGlobalFromUrl();
  } else {
    loadPaperLookup({ forceRetry: false, focusQuery: false });
  }

  window.__RESEARCH_PREVIEW__ = {
    isReady: function () { return Boolean(lookupData); },
    isPageReady: function () { return true; },
    getSelectedPaper: function () { return activeSlug || ""; },
    selectPaper: function (slug) {
      if (isGlobalMode) selectGlobalPaper(slug, { focusQuery: false, syncUrl: true });
      else commitPaperSelection(slug);
    },
    getPaper: function () { return lookupData ? lookupData.paper : null; },
    search: function (q, ed) { return runSearch(q, ed || "all"); },
    normalizeQuery: normalizeQuery,
    canonicalCitation: canonicalCitation
  };
})();
