/* Interactive Lean Paper Reader — native `lean-correspondence/v1` client.
 *
 * Reads canonical generated JSON files:
 *   - correspondence.json (`lean-correspondence/v1`)
 *   - declarations.json (`lean-declarations/v1`, loaded lazily on first panel open)
 *   - proofs.json (optional `lean-proofs/v1`, loaded lazily on first proof expansion)
 *
 * Works both over HTTP/HTTPS (direct fetch of JSON so content updates never touch code)
 * and offline via file:// (dynamic local `.js` global fallback with zero CORS errors).
 * Zero external requests, zero CDNs, zero telemetry.
 */
(function () {
  "use strict";

  var LEAN_KEYWORDS = new Set([
    "theorem", "lemma", "def", "noncomputable", "abbrev", "structure", "class",
    "instance", "inductive", "where", "private", "protected", "open", "scoped",
    "namespace", "section", "end", "variable", "by", "fun", "let", "have",
    "obtain", "exact", "refine", "intro", "rintro", "apply", "rw", "simp",
    "simp_rw", "simp_only", "simpa", "calc", "rcases", "cases", "induction",
    "match", "with", "if", "then", "else", "for", "in", "do", "return", "show",
    "from", "at", "using", "filter_upwards", "by_contra", "push_neg", "push",
    "linarith", "positivity", "ring", "omega", "norm_num", "field_simp",
    "constructor", "ext", "unfold", "dsimp", "change", "congr", "infer_instance",
    "set", "choose", "sorry", "admit", "by_cases", "specialize", "exact_mod_cast"
  ]);

  var LEAN_TYPES = new Set([
    "Prop", "Type", "Sort", "ℕ", "ℤ", "ℝ", "ℝ≥0∞", "ℝ≥0", "EReal", "Fin", "Set",
    "Measure", "MeasureTheory", "Filter", "Finset", "IsProbabilityMeasure",
    "SigmaFinite", "MeasurableSpace", "MeasurableSingletonClass", "Measurable",
    "MeasurableSet", "Tendsto", "Summable", "HasSum", "TopologicalSpace",
    "SeparableSpace", "InformationTheory", "ENNReal", "Real", "Nat", "Function",
    "ModelPoint", "IsProbModel", "atTop", "nhds"
  ]);

  var ICON_CHECK =
    '<svg class="lr-trigger-icon" viewBox="0 0 16 16" aria-hidden="true" focusable="false">' +
    '<path fill="currentColor" d="M6.6 11.7 3.2 8.3l1.1-1.1 2.3 2.3 5.1-5.1 1.1 1.1z"/></svg>';

  var ICON_INFO =
    '<svg class="lr-trigger-icon" viewBox="0 0 16 16" aria-hidden="true" focusable="false">' +
    '<path fill="currentColor" d="M8 2a6 6 0 1 0 0 12A6 6 0 0 0 8 2zm0 1.4a4.6 4.6 0 1 1 0 9.2 4.6 4.6 0 0 1 0-9.2zM7.2 5h1.6v1.6H7.2V5zm0 2.8h1.6V11H7.2V7.8z"/></svg>';

  var ICON_ROUTE =
    '<svg class="lr-trigger-icon" viewBox="0 0 16 16" aria-hidden="true" focusable="false">' +
    '<path fill="currentColor" d="M3 4.5h6.5a2.5 2.5 0 0 1 0 5H7.2l1.6 1.6-1 1L4.5 8.8l3.3-3.3 1 1L7.2 8h2.3a1 1 0 0 0 0-2H3V4.5z"/></svg>';

  var state = {
    corr: null,             // parsed correspondence.json
    verification: null,     // optional parsed verification-record.json
    verificationUrl: "",    // optional meta[name="lean-reader-verification"]
    edition: "reading",     // active paper edition key
    pdfs: {},               // edition -> relative pdf path
    itemsById: {},          // id -> item
    itemOrder: [],          // ordered list of item ids
    passagesById: {},       // passage id -> passage
    declTexts: null,        // loaded declarations.json map: name -> { signature, type, doc }
    declTextsPromise: null,
    proofTexts: null,       // loaded proofs.json map: name -> proof string
    proofTextsPromise: null,
    hasProofs: false,
    knownRefs: new Map(),   // short/full Lean name -> full Lean name
    activeId: null,
    activePassage: null,
    activeDecl: null,
    activeTraceIdx: null,
    activeClaimHighlight: null, // { claimIdx, rowIdx, declName, fragments }
    viewMode: "closed",     // "closed" | "item" | "passage" | "decl" | "index"
    navStack: [],           // [{ viewMode, id, decl, label }]
    origin: null,           // { viewMode, id, label }
    openerEl: null,
    wide: false,
    indexTab: "items",      // "items" | "passages" | "declarations"
    indexQuery: "",
    indexFilter: "all",
    passageFilter: "all",
    indexLimit: 60,
    mainDeclLimit: 10,
    otherDeclLimit: 10,
    groupLimits: {},        // groupKey -> limit
    openGroups: {},         // groupKey -> boolean
    declViewPref: {},       // declName -> "source" | "type"
    triggersById: {},       // itemId -> [button]
    domById: {},            // itemId -> paper DOM container/element
    inspectedEl: null,
    panelEl: null,
    panelHeadEl: null,
    panelBodyEl: null,
    scrimEl: null,
    liveEl: null,
    suppressHash: false
  };

  function esc(str) {
    if (str === null || str === undefined) return "";
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  // A Lean comment is stored as one line. The entries of a list in it get their own lines again.
  // Plain-text formulas outside backtick code spans get matching subscripts and superscripts.
  function formatDoc(text) {
    if (!text) return "";
    var parts = text.replace(/([:;]) - /g, "$1\n").split(/(`[^`]+`)/g);
    var s = parts.map(function (part) {
      if (part.length >= 2 && part[0] === "`" && part[part.length - 1] === "`") {
        return "<code>" + codeGlyphs(esc(part.slice(1, -1))) + "</code>";
      }
      var chunk = typesetScripts(esc(part));
      return chunk.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
    }).join("");
    return s.replace(/\n/g, "<br>– ");
  }

  // Subscripts and superscripts of plain-text formulas: Z_n, e^{−Cn}, 2^(−j), Z_t^(j).
  // Lean names such as prop_cesaro keep their underscores.
  var SCRIPT_GROUP = "\\{[^{}]*(?:\\{[^{}]*\\}[^{}]*)*\\}|\\([^()]*(?:\\([^()]*\\)[^()]*)*\\)|[0-9]+(?![A-Za-z0-9_])";
  var SCRIPT_RUN = new RegExp(
    "(^|[^A-Za-z0-9_^])([A-Za-z0-9]{0,2}|limsup|liminf|lim|sup|inf|min|max|log)((?:[_^](?:" + SCRIPT_GROUP +
    "|⊗[A-Za-z0-9]|[∞*](?![A-Za-z0-9])|[+−-](?![A-Za-z0-9{(])|[A-Za-zα-ωΑ-Ωℝℕℤℚℂ\\u{1D400}-\\u{1D7FF}](?![A-Za-z0-9])))+)",
    "gu"
  );
  var SCRIPT_ONE = new RegExp("([_^])(" + SCRIPT_GROUP + "|⊗[A-Za-z0-9]|.)", "gu");

  // The same signs written with Unicode characters are set like all others. Many fonts lack some of them, such as ⱼ.
  var INDEX_CHARACTERS = {
    sub: ["₀₁₂₃₄₅₆₇₈₉₊₋₌ᵢⱼₖₗₘₙᵣₛₜ", "0123456789+−=ijklmnrst"],
    sup: ["⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼ᵃⁱʲᵏᵐⁿˢᵗˣᴶᵀ", "0123456789+−=aijkmnstxJT"]
  };

  function typesetIndices(html) {
    return Object.keys(INDEX_CHARACTERS).reduce(function (result, tag) {
      var written = INDEX_CHARACTERS[tag][0], meant = INDEX_CHARACTERS[tag][1];
      return result.replace(new RegExp("[" + written + "]+", "g"), function (run) {
        return "<" + tag + ">" + run.split("").map(function (sign) { return meant[written.indexOf(sign)]; }).join("") + "</" + tag + ">";
      });
    }, html);
  }

  // A line of text can end after a relation sign, but not before it.
  var RELATION = / (=|&lt;|&gt;|[≤≥≠∈→⇔∼≪]) /g;

  function typesetScripts(escaped) {
    var previous, result = escaped;
    do {
      previous = result;
      result = result.replace(SCRIPT_RUN, function (match, before, base, run) {
        return before + base + run.replace(SCRIPT_ONE, function (whole, mark, value) {
          var tag = mark === "_" ? "sub" : "sup";
          var grouped = value.length > 2 && (value[0] === "{" || (value[0] === "(" && value.length > 3));
          return "<" + tag + ">" + (grouped ? typesetScripts(value.slice(1, -1)) : value) + "</" + tag + ">";
        });
      });
    } while (result !== previous);
    return typesetIndices(result).replace(RELATION, "\u00a0$1 ");
  }

  var REFERENCE = /\[([A-Z]+-[A-Za-z0-9_-]+)\]/g;

  // A reference reads as the number that the paper prints. Where it prints none, it shows the identifier.
  function referenceText(item, id) {
    var place = item && (itemEditionInfo(item, state.edition) || (item.editions && item.editions.reading));
    return place && place.label ? esc(place.label) : "[" + esc(id) + "]";
  }

  // The same words without links, for a text inside a button.
  function formatPreview(text) {
    return typesetScripts(esc(text || "")).replace(REFERENCE, function (match, id) {
      return referenceText(state.itemsById[id], id);
    });
  }

  function formatProse(text) {
    if (!text) return "";
    return typesetScripts(esc(text)).replace(REFERENCE, function (match, id) {
      var item = state.itemsById[id];
      if (item) {
        var lbl = itemLabel(item);
        var shown = referenceText(item, id);
        var cls = "lr-inline-ref" + (shown[0] === "[" ? "" : " lr-inline-ref--printed");
        if (item.status === "definition" || item.status === "convention") cls += " lr-inline-ref--definition";
        else if (item.status === "assumption") cls += " lr-inline-ref--assumption";
        else if (item.status === "not-separate") cls += " lr-inline-ref--alternate";
        return '<button type="button" class="' + cls + '" data-follow-item="' + esc(id) +
          '" title="Inspect ' + esc(lbl) + " (" + esc(id) + ')" aria-label="Inspect ' +
          esc(lbl) + " (" + esc(id) + ')">' + shown + "</button>";
      }
      var passage = state.passagesById[id];
      if (passage) {
        var plbl = passageLabel(passage);
        return '<button type="button" class="lr-inline-ref" data-follow-passage="' + esc(id) +
          '" title="Inspect passage: ' + esc(plbl) + " (" + esc(id) + ')" aria-label="Inspect passage ' +
          esc(plbl) + " (" + esc(id) + ')">[' + esc(id) + "]</button>";
      }
      return match;
    });
  }

  function metaContent(name, fallback) {
    var el = document.querySelector('meta[name="' + name + '"]');
    return (el && el.getAttribute("content")) || fallback || "";
  }

  function announce(msg) {
    if (!state.liveEl) return;
    state.liveEl.textContent = "";
    window.setTimeout(function () {
      if (state.liveEl) state.liveEl.textContent = msg;
    }, 20);
  }

  function loadScriptGlobal(jsUrl, globalKey, label) {
    if (window[globalKey]) return Promise.resolve(window[globalKey]);
    return new Promise(function (resolve, reject) {
      var s = document.createElement("script");
      s.src = jsUrl;
      s.onload = function () {
        if (window[globalKey]) resolve(window[globalKey]);
        else reject(new Error("Missing " + globalKey + " in " + jsUrl));
      };
      s.onerror = function () {
        reject(new Error("Could not load " + label + " or " + jsUrl));
      };
      document.head.appendChild(s);
    });
  }

  // Dual loader: HTTP/HTTPS fetches JSON directly; file:// loads generated sibling `.js`
  // The data files lie beside the page. No other address is ever loaded.
  function loadJsonResource(jsonUrl, globalKey) {
    if (!/^[\w-]+\.json$/.test(jsonUrl)) return Promise.reject(new Error("Not a data file of this page: " + jsonUrl));
    var jsFallbackUrl = jsonUrl.replace(/\.json$/i, ".js");

    var isHttp = window.location.protocol === "http:" || window.location.protocol === "https:";
    if (isHttp && typeof window.fetch === "function") {
      return window.fetch(jsonUrl, { cache: "no-cache" })
        .then(function (resp) {
          if (!resp.ok) throw new Error("HTTP " + resp.status);
          return resp.json();
        })
        .catch(function () {
          return loadScriptGlobal(jsFallbackUrl, globalKey, jsonUrl);
        });
    }
    return loadScriptGlobal(jsFallbackUrl, globalKey, jsonUrl);
  }

  function loadVerificationRecord(verUrl) {
    if (!/^(?:\.\.\/){0,3}(?:verification\/)?[\w-]+\.json$/.test(verUrl)) {
      return Promise.reject(new Error("Not a local verification record: " + verUrl));
    }
    var isHttp = window.location.protocol === "http:" || window.location.protocol === "https:";
    if (isHttp && typeof window.fetch === "function") {
      return window.fetch(verUrl, { cache: "no-cache" })
        .then(function (resp) {
          if (!resp.ok) throw new Error("HTTP " + resp.status);
          return resp.json();
        });
    }
    if (verUrl === "verification/replay.json") {
      return loadScriptGlobal("verification/replay.js", "__LEAN_VERIFICATION__", verUrl);
    }
    if (/^[\w-]+\.json$/.test(verUrl)) {
      return loadJsonResource(verUrl, "__LEAN_VERIFICATION__");
    }
    return Promise.resolve(null);
  }

  function ensureDeclTexts() {
    if (state.declTexts !== null) return Promise.resolve(state.declTexts);
    var url = metaContent("lean-reader-declarations", "");
    if (!url) {
      state.declTexts = {};
      return Promise.resolve(state.declTexts);
    }
    if (!state.declTextsPromise) {
      state.declTextsPromise = loadJsonResource(url, "__LEAN_DECLARATIONS__")
        .then(function (obj) {
          state.declTexts = (obj && obj.declarations) || obj || {};
          return state.declTexts;
        })
        .catch(function () {
          state.declTexts = {};
          return state.declTexts;
        });
    }
    return state.declTextsPromise;
  }

  function ensureProofTexts() {
    if (state.proofTexts !== null) return Promise.resolve(state.proofTexts);
    var url = metaContent("lean-reader-proofs", "");
    if (!url) {
      state.proofTexts = {};
      return Promise.resolve(state.proofTexts);
    }
    if (!state.proofTextsPromise) {
      state.proofTextsPromise = loadJsonResource(url, "__LEAN_PROOFS__")
        .then(function (obj) {
          state.proofTexts = (obj && obj.proofs) || obj || {};
          return state.proofTexts;
        })
        .catch(function () {
          state.proofTexts = {};
          return state.proofTexts;
        });
    }
    return state.proofTextsPromise;
  }

  var CANONICAL_EDITIONS = ["reading", "article", "supplement"];

  function availableEditions() {
    var paperEds = (state.corr && state.corr.paper && state.corr.paper.editions) || {};
    var keys = Object.keys(paperEds);
    if (!keys.length) return [state.edition || "reading"];
    var ordered = [];
    CANONICAL_EDITIONS.forEach(function (k) {
      if (paperEds[k]) ordered.push(k);
    });
    keys.forEach(function (k) {
      if (paperEds[k] && ordered.indexOf(k) === -1) ordered.push(k);
    });
    return ordered.length ? ordered : [state.edition || "reading"];
  }

  function editionName(edKey) {
    var paperEds = (state.corr && state.corr.paper && state.corr.paper.editions) || {};
    return (paperEds[edKey] && paperEds[edKey].name) || edKey;
  }

  function plural(n, singular, pluralForm) {
    var count = Number(n) || 0;
    return count + " " + (count === 1 ? singular : (pluralForm || singular + "s"));
  }

  function itemEditionInfo(item, editionKey) {
    if (!item || !item.editions) return null;
    return item.editions[editionKey || state.edition] || null;
  }

  function sectionName(section) {
    return /^Appendix\b/.test(section.number) ? section.number : "Section " + section.number;
  }

  function editionPlaceText(info) {
    if (!info) return "";
    if (info.label) return info.label;
    if (info.section && info.section.number) return sectionName(info.section);
    if (info.section && info.section.title) return info.section.title;
    return "";
  }

  function editionSectionText(record, editionKey) {
    var ed = itemEditionInfo(record, editionKey || state.edition);
    if (!ed && record && record.editions) {
      var eds = availableEditions();
      for (var i = 0; i < eds.length; i++) {
        if (record.editions[eds[i]]) { ed = record.editions[eds[i]]; break; }
      }
    }
    if (ed && ed.section && ed.section.number) return sectionName(ed.section);
    if (ed && ed.section && ed.section.title) return ed.section.title;
    return "";
  }

  function itemLabel(item) {
    if (!item) return "";
    var ed = itemEditionInfo(item, state.edition);
    if ((!ed || !ed.label) && item.editions) {
      var eds = availableEditions();
      for (var i = 0; i < eds.length; i++) {
        var cand = item.editions[eds[i]];
        if (cand && cand.label) { ed = cand; break; }
      }
    }
    if (ed && ed.label) return ed.label;
    if (item.title) return item.title;
    var sec = editionSectionText(item, state.edition);
    if (sec) return sec + " (" + item.id + ")";
    return item.id;
  }

  var KIND_ABBREV = [
    [/\bthms?\.?\b/g, "theorem"],
    [/\blems?\.?\b/g, "lemma"],
    [/\bprops?\.?\b/g, "proposition"],
    [/\bcors?\.?\b/g, "corollary"],
    [/\bdefns?\.?\b/g, "definition"],
    [/\bdefs?\.?\b/g, "definition"],
    [/\bexs?\.?\b/g, "example"],
    [/\brems?\.?\b/g, "remark"],
    [/\bassumps?\.?\b/g, "assumption"],
    [/\bconds?\.?\b/g, "condition"],
    [/\bsecs?\.?\b/g, "section"],
    [/\bapp\.?\b/g, "appendix"],
    [/\beqns?\.?\b/g, "display"],
    [/\beqs?\.?\b/g, "display"],
    [/\bequations?\b/g, "display"]
  ];

  function normalizeQuery(str) {
    if (!str) return "";
    var s = String(str).normalize("NFKC").toLowerCase();
    s = s.replace(/[\u2010-\u2015\u2212]/g, "-");
    s = s.replace(/\s*\(\s*/g, "(").replace(/\s*\)\s*/g, ")");
    s = s.replace(/([a-z])\(/g, "$1 (");
    s = s.replace(/([0-9])\s+\(([a-z0-9]+)\)/g, "$1($2)");
    return s.replace(/\s+/g, " ").trim();
  }

  function canonicalCitation(str) {
    var s = normalizeQuery(str);
    KIND_ABBREV.forEach(function (pair) {
      s = s.replace(pair[0], pair[1]);
    });
    s = s.replace(/(\b[a-z]?\d+\.\d+)([a-z])\b/g, "$1($2)");
    s = s.replace(/\bdisplay\s*\(([^)]+)\)/g, "display ($1)");
    return s.replace(/\s+/g, " ").trim();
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
      push(lblNorm);
      push(lblCite);
      if (lblNorm.indexOf("(") !== -1) {
        push(lblNorm.replace(/[()]/g, "").replace(/\s+/g, " ").trim());
      }
    }
    if (info.number !== null && info.number !== undefined && String(info.number).trim()) {
      var numNorm = normalizeQuery(info.number);
      var numCite = canonicalCitation(info.number);
      push(numNorm);
      push(numCite);
      if (numNorm.charAt(0) !== "(") push("(" + numNorm + ")");
    }
    return forms;
  }

  function matchItemRecord(item, rawQuery) {
    var qNorm = normalizeQuery(rawQuery);
    if (!qNorm) {
      return { item: item, tier: 0, matchedEditions: [], exactEditions: [] };
    }
    var qCite = canonicalCitation(rawQuery);
    var eds = availableEditions();
    var matchedEditions = [];
    var exactEditions = [];
    var bestEdLevel = 99;
    var sectionHit = false;

    eds.forEach(function (edKey) {
      var info = itemEditionInfo(item, edKey);
      if (!info) return;
      var level = 99;
      if (info.label) {
        var lblNorm = normalizeQuery(info.label);
        var lblCite = canonicalCitation(info.label);
        var numNorm = info.number ? normalizeQuery(info.number) : "";
        var forms = editionExactForms(info);
        if (forms.indexOf(qNorm) !== -1 || forms.indexOf(qCite) !== -1) {
          level = 1;
        } else if (
          qCite.length >= 2 && (
            lblCite.indexOf(qCite) === 0 ||
            lblNorm.indexOf(qNorm) === 0 ||
            (numNorm && (numNorm.indexOf(qCite) === 0 || numNorm.indexOf(qNorm) === 0)) ||
            (numNorm && qCite.charAt(0) === "(" && ("(" + numNorm + ")").indexOf(qCite) === 0)
          )
        ) {
          level = 2;
        } else if (lblCite.indexOf(qCite) !== -1 || lblNorm.indexOf(qNorm) !== -1 ||
                   (numNorm && qNorm.length >= 2 && numNorm.indexOf(qNorm) !== -1)) {
          level = 3;
        }
      }
      if (level < 99) {
        matchedEditions.push({ edition: edKey, level: level, info: info });
        if (level === 1) exactEditions.push(edKey);
        if (level < bestEdLevel) bestEdLevel = level;
      }
      var secText = normalizeQuery(
        [editionSectionText(item, edKey), (info.section && info.section.title) || "", (info.section && info.section.number) || ""].join(" ")
      );
      if (secText && (secText.indexOf(qNorm) !== -1 || secText.indexOf(qCite) !== -1)) {
        sectionHit = true;
      }
    });

    var idLower = (item.id || "").toLowerCase();
    var exactId = idLower === qNorm;
    if (bestEdLevel === 1) return { item: item, tier: 1, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (exactId) return { item: item, tier: 2, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (bestEdLevel === 2) return { item: item, tier: 3, matchedEditions: matchedEditions, exactEditions: exactEditions };
    if (bestEdLevel === 3) return { item: item, tier: 4, matchedEditions: matchedEditions, exactEditions: exactEditions };

    var hay = normalizeQuery([
      item.id, item.title || "", item.kind || "", item.status || "", item.statement || "",
      (item.lean || []).map(function (d) { return d.name; }).join(" ")
    ].join(" "));
    if (sectionHit || hay.indexOf(qNorm) !== -1 || hay.indexOf(qCite) !== -1) {
      return { item: item, tier: 5, matchedEditions: matchedEditions, exactEditions: exactEditions };
    }
    return null;
  }

  function searchItems(rawQuery, filterMode) {
    var mode = filterMode || "all";
    var qNorm = normalizeQuery(rawQuery || "");
    var hits = [];
    state.itemOrder.forEach(function (id, orderIdx) {
      var it = state.itemsById[id];
      if (!it) return;
      if (mode === "anchored" && !itemReadingAnchor(it)) return;
      if (mode === "explained" && !it.explanation) return;
      if (mode === "verified" && it.status !== "verified" && !(it.status === "parts" && allPartsVerified(it))) return;
      if (mode === "special" && ["assumption", "definition", "not-separate", "convention", "partial"].indexOf(it.status) === -1) return;
      if (mode === "excluded" && it.status !== "excluded" && it.status !== "not-formalized" && it.status !== "partial" && !(it.status === "parts" && hasUnverifiedPart(it))) return;
      var m = matchItemRecord(it, qNorm);
      if (m) {
        m.orderIdx = orderIdx;
        hits.push(m);
      }
    });
    if (qNorm) {
      hits.sort(function (a, b) {
        return a.tier !== b.tier ? a.tier - b.tier : a.orderIdx - b.orderIdx;
      });
    }
    // Detect cross-edition same-number collisions or multi-statement exact ties
    var exactHits = hits.filter(function (h) { return h.tier === 1 && h.exactEditions.length > 0; });
    var collisionKind = null;
    if (exactHits.length >= 2) {
      var distinctParents = [];
      exactHits.forEach(function (h) {
        var rootId = h.item.parent || h.item.id;
        if (distinctParents.indexOf(rootId) === -1) distinctParents.push(rootId);
      });
      if (distinctParents.length >= 2) {
        var edSets = {};
        exactHits.forEach(function (h) {
          edSets[h.exactEditions.slice().sort().join(",")] = true;
        });
        collisionKind = Object.keys(edSets).length >= 2 ? "cross-edition" : "multi-statement";
      }
    }
    return { hits: hits, collisionKind: collisionKind, exactCount: exactHits.length };
  }

  function sampleLookupExamples() {
    var eds = availableEditions();
    var secondaryEds = eds.filter(function (e) { return e !== state.edition; });
    var picks = [];
    function addPick(lbl) {
      if (lbl && picks.indexOf(lbl) === -1) picks.push(lbl);
    }
    // 1. Prefer a renumbered or supplement/article-distinct printed label
    for (var i = 0; i < state.itemOrder.length && picks.length < 1; i++) {
      var it = state.itemsById[state.itemOrder[i]];
      var primary = itemEditionInfo(it, state.edition);
      for (var j = 0; j < secondaryEds.length; j++) {
        var sec = itemEditionInfo(it, secondaryEds[j]);
        if (sec && sec.label && (!primary || sec.label !== primary.label)) {
          addPick(sec.label);
          break;
        }
      }
    }
    // 2. Include a display alias or a main numbered theorem
    for (var k = 0; k < state.itemOrder.length && picks.length < 2; k++) {
      var it2 = state.itemsById[state.itemOrder[k]];
      if (it2.kind === "theorem" && !it2.parent) {
        var info2 = itemEditionInfo(it2, state.edition) || (secondaryEds[0] && itemEditionInfo(it2, secondaryEds[0]));
        if (info2 && info2.label) addPick(info2.label);
      }
    }
    // 3. Include a display or first permanent ID
    for (var m = 0; m < state.itemOrder.length && picks.length < 3; m++) {
      var it3 = state.itemsById[state.itemOrder[m]];
      if (it3.kind === "display") {
        var dInfo = (secondaryEds.length && itemEditionInfo(it3, secondaryEds[secondaryEds.length - 1])) || itemEditionInfo(it3, state.edition);
        if (dInfo && dInfo.label) addPick(dInfo.label);
      }
    }
    if (picks.length < 3 && state.itemOrder.length) {
      addPick(state.itemOrder[0]);
    }
    return picks;
  }

  function crossEditionSummary(item) {
    var eds = availableEditions();
    var labels = [];
    eds.forEach(function (edKey) {
      var info = itemEditionInfo(item, edKey);
      if (info && info.label) {
        labels.push({ edition: edKey, name: editionName(edKey), label: info.label });
      }
    });
    if (labels.length < 2) return "";
    var distinct = {};
    labels.forEach(function (x) { distinct[x.label] = true; });
    if (Object.keys(distinct).length < 2) return "";
    return labels.map(function (x) { return x.name + ": " + x.label; }).join(" ↔ ");
  }

  function passageLabel(passage) {
    if (!passage) return "";
    if (passage.title) return passage.title;
    var sec = editionSectionText(passage, state.edition);
    if (sec) return sec + " (" + passage.id + ")";
    return passage.id;
  }

  function passageStatusMeta(passage) {
    var st = (passage && passage.status) || "formalized";
    if (st === "formalized") {
      return { pillLabel: "Formalized passage", pillClass: "", tagClass: "", icon: ICON_CHECK };
    }
    if (st === "not-formalized") {
      return { pillLabel: "Not formalized", pillClass: "lr-status-pill--alternate", tagClass: "lr-role-tag--special", icon: ICON_ROUTE };
    }
    if (st === "excluded") {
      return { pillLabel: "Open question or comparison", pillClass: "lr-status-pill--neutral", tagClass: "lr-role-tag--neutral", icon: ICON_INFO };
    }
    return { pillLabel: st, pillClass: "lr-status-pill--alternate", tagClass: "lr-role-tag--special", icon: ICON_INFO };
  }

  function itemReadingAnchor(item) {
    var ed = itemEditionInfo(item, state.edition);
    return ed ? (ed.anchor || ed.container || null) : null;
  }

  function itemReadingContainer(item) {
    var ed = itemEditionInfo(item, state.edition);
    return ed ? (ed.container || ed.anchor || null) : null;
  }

  function allPartsVerified(item) {
    if (!item || !item.parts || !item.parts.length) return false;
    return item.parts.every(function (pid) {
      var child = state.itemsById[pid];
      return child && child.status === "verified";
    });
  }

  function hasUnverifiedPart(item) {
    if (!item || !item.parts || !item.parts.length) return false;
    return item.parts.some(function (pid) {
      var child = state.itemsById[pid];
      return child && (child.status === "excluded" || child.status === "not-formalized");
    });
  }

  function statusMeta(item) {
    var vocab = (state.corr && state.corr.vocabulary && state.corr.vocabulary.status) || {};
    var st = item ? item.status : "verified";

    if (st === "verified") {
      return {
        buttonLabel: "Lean verified",
        pillLabel: "Lean verified",
        sentence: vocab.verified || "Lean verified: checked by the Lean kernel and independently reviewed.",
        triggerClass: "",
        pillClass: "",
        inspectClass: "lr-inspected",
        chipClass: "",
        partClass: "",
        icon: ICON_CHECK
      };
    }
    if (st === "parts") {
      var allOk = allPartsVerified(item);
      var partial = hasUnverifiedPart(item);
      return {
        buttonLabel: allOk ? "Lean verified" : (partial ? "Partial Lean coverage" : "Lean parts"),
        pillLabel: allOk ? "Lean verified (all parts)" : (partial ? "Partial Lean coverage" : "Multi-part record"),
        sentence: vocab.parts || "Each part has its own record.",
        triggerClass: partial ? "lr-trigger--alternate" : "",
        pillClass: partial ? "lr-status-pill--alternate" : "",
        inspectClass: partial ? "lr-inspected--alternate" : "lr-inspected",
        chipClass: partial ? "lr-chip--alternate" : "",
        partClass: partial ? "lr-part-trigger--alternate" : "",
        icon: allOk ? ICON_CHECK : ICON_INFO
      };
    }
    if (st === "definition") {
      return {
        buttonLabel: "Lean definition",
        pillLabel: "Lean definition",
        sentence: vocab.definition || "Lean definition: compared and reviewed; a definition has nothing to prove.",
        triggerClass: "lr-trigger--definition",
        pillClass: "lr-status-pill--definition",
        inspectClass: "lr-inspected--definition",
        chipClass: "lr-chip--definition",
        partClass: "lr-part-trigger--definition",
        icon: ICON_INFO
      };
    }
    if (st === "assumption") {
      return {
        buttonLabel: "Assumption",
        pillLabel: "Assumption",
        sentence: vocab.assumption || "Assumption: Lean states this condition and uses it as a hypothesis. It is not proved.",
        triggerClass: "lr-trigger--assumption",
        pillClass: "lr-status-pill--assumption",
        inspectClass: "lr-inspected--assumption",
        chipClass: "lr-chip--assumption",
        partClass: "lr-part-trigger--assumption",
        icon: ICON_INFO
      };
    }
    if (st === "not-separate") {
      return {
        buttonLabel: "No separate Lean statement",
        pillLabel: "No separate Lean statement",
        sentence: vocab["not-separate"] || "No separate Lean statement: this display is a step of a printed proof, and the Lean proof takes another route.",
        triggerClass: "lr-trigger--alternate",
        pillClass: "lr-status-pill--alternate",
        inspectClass: "lr-inspected--alternate",
        chipClass: "lr-chip--alternate",
        partClass: "lr-part-trigger--alternate",
        icon: ICON_ROUTE
      };
    }
    if (st === "not-formalized") {
      return {
        buttonLabel: "Not formalized",
        pillLabel: "Not formalized",
        sentence: vocab["not-formalized"] || "Not formalized: no Lean proof is recorded for this item.",
        triggerClass: "lr-trigger--alternate",
        pillClass: "lr-status-pill--alternate",
        inspectClass: "lr-inspected--alternate",
        chipClass: "lr-chip--alternate",
        partClass: "lr-part-trigger--alternate",
        icon: ICON_ROUTE
      };
    }
    if (st === "excluded") {
      return {
        buttonLabel: "Excluded",
        pillLabel: "Excluded from formalization",
        sentence: vocab.excluded || "Excluded: this item lies outside the scope of the Lean formalization.",
        triggerClass: "lr-trigger--neutral",
        pillClass: "lr-status-pill--neutral",
        inspectClass: "lr-inspected--neutral",
        chipClass: "lr-chip--neutral",
        partClass: "lr-part-trigger--neutral",
        icon: ICON_INFO
      };
    }
    if (st === "covered") {
      var parentItem = item.covered_by && state.itemsById[item.covered_by];
      var parentLbl = parentItem ? itemLabel(parentItem) : (item.covered_by || "whole statement");
      var parentUnverified = parentItem && (parentItem.status === "excluded" || parentItem.status === "not-formalized");
      return {
        buttonLabel: item.part ? (parentUnverified ? "(" + item.part + ") " + statusMeta(parentItem).buttonLabel : "Lean (" + item.part + ")") : "Covered",
        pillLabel: "Covered by " + parentLbl,
        sentence: vocab.covered || "Covered by the record of the whole statement.",
        triggerClass: parentUnverified ? "lr-trigger--neutral" : "",
        pillClass: parentUnverified ? "lr-status-pill--neutral" : "",
        inspectClass: parentUnverified ? "lr-inspected--neutral" : "lr-inspected",
        chipClass: parentUnverified ? "lr-chip--neutral" : "",
        partClass: parentUnverified ? "lr-part-trigger--neutral" : "",
        icon: parentUnverified ? ICON_INFO : ICON_CHECK
      };
    }
    if (st === "partial") {
      return {
        buttonLabel: "Partially verified",
        pillLabel: "Partially verified",
        sentence: vocab.partial || "Partially verified: Lean proves at least one claim of this record while another claim remains outside Lean or unformalized.",
        triggerClass: "lr-trigger--alternate",
        pillClass: "lr-status-pill--alternate",
        inspectClass: "lr-inspected--alternate",
        chipClass: "lr-chip--alternate",
        partClass: "lr-part-trigger--alternate",
        icon: ICON_INFO
      };
    }
    if (st === "convention") {
      return {
        buttonLabel: "Convention",
        pillLabel: "Convention",
        sentence: vocab.convention || "Convention: how the formalization represents an object that the paper takes for granted.",
        triggerClass: "lr-trigger--definition",
        pillClass: "lr-status-pill--definition",
        inspectClass: "lr-inspected--definition",
        chipClass: "lr-chip--definition",
        partClass: "lr-part-trigger--definition",
        icon: ICON_INFO
      };
    }
    return {
      buttonLabel: st,
      pillLabel: st,
      sentence: vocab[st] || "",
      triggerClass: "lr-trigger--notes",
      pillClass: "lr-status-pill--alternate",
      inspectClass: "lr-inspected",
      chipClass: "",
      partClass: "lr-part-trigger--alternate",
      icon: ICON_INFO
    };
  }

  function indexCorrespondence(corr) {
    state.corr = corr;
    state.itemsById = {};
    state.itemOrder = [];
    state.passagesById = {};
    state.knownRefs = new Map();

    var tally = { verified: 0, definition: 0 };
    (corr.items || []).forEach(function (item) {
      state.itemsById[item.id] = item;
      state.itemOrder.push(item.id);
      if (item.status in tally) tally[item.status] += 1;
    });
    var counts = corr.counts || {};
    if (counts.definitions === undefined && counts.verified_records === tally.verified + tally.definition) {
      corr.counts = Object.assign({}, counts, { verified_records: tally.verified, definitions: tally.definition });
    }
    (corr.passages || []).forEach(function (p) {
      state.passagesById[p.id] = p;
    });

    var decls = corr.declarations || {};
    var shortNames = new Map(); // a short name links only if one declaration has it
    Object.keys(decls).forEach(function (fullName) {
      var shortName = fullName.split(".").pop();
      state.knownRefs.set(fullName, fullName);
      shortNames.set(shortName, shortNames.has(shortName) ? null : fullName);
    });
    shortNames.forEach(function (fullName, shortName) {
      if (fullName && !state.knownRefs.has(shortName)) state.knownRefs.set(shortName, fullName);
    });
  }

  // Zero-dependency Lean 4 syntax highlighter with clickable project identifiers
  function codeGlyphs(escaped) {
    var indices = "ₕₖₗₘₙₚₛₜ";
    return escaped.replace(/[ₕₖₗₘₙₚₛₜᗮ‣]/g, function (ch) {
      var tag = ch === "ᗮ" ? "sup" : ch === "‣" ? "span" : "sub";
      var sign = ch === "ᗮ" ? "⊥" : ch === "‣" ? "▸" : "hklmnpst"[indices.indexOf(ch)];
      return "<" + tag + ' class="lr-code-glyph" data-glyph="' + sign + '"><span>' + ch + "</span></" + tag + ">";
    });
  }

  function highlightLean(code, currentDeclName) {
    if (!code) return "";
    var out = [];
    var i = 0;
    var n = code.length;

    while (i < n) {
      if (code[i] === "/" && code[i + 1] === "-") {
        var start = i;
        var depth = 1;
        i += 2;
        while (i < n && depth > 0) {
          if (code[i] === "/" && code[i + 1] === "-") { depth++; i += 2; }
          else if (code[i] === "-" && code[i + 1] === "/") { depth--; i += 2; }
          else { i++; }
        }
        out.push('<span class="lr-tok-cmt">' + codeGlyphs(esc(code.slice(start, i))) + "</span>");
        continue;
      }
      if (code[i] === "-" && code[i + 1] === "-") {
        var ls = i;
        while (i < n && code[i] !== "\n") i++;
        out.push('<span class="lr-tok-cmt">' + codeGlyphs(esc(code.slice(ls, i))) + "</span>");
        continue;
      }
      if (code[i] === '"') {
        var ss = i;
        i++;
        while (i < n) {
          if (code[i] === "\\" && i + 1 < n) { i += 2; continue; }
          if (code[i] === '"') { i++; break; }
          i++;
        }
        out.push('<span class="lr-tok-str">' + codeGlyphs(esc(code.slice(ss, i))) + "</span>");
        continue;
      }
      var two = code.slice(i, i + 2);
      if (two === ":=" || two === "=>" || two === "|>" || two === "∀ᵐ" ||
          two === "∀ᶠ" || two === "∃ᶠ" || two === "∫⁻") {
        out.push('<span class="lr-tok-op">' + esc(two) + "</span>");
        i += 2;
        continue;
      }
      if (code.slice(i, i + 4) === "ℝ≥0∞") {
        out.push('<span class="lr-tok-type">ℝ≥0∞</span>');
        i += 4;
        continue;
      }
      if (code.slice(i, i + 3) === "ℝ≥0") {
        out.push('<span class="lr-tok-type">ℝ≥0</span>');
        i += 3;
        continue;
      }
      if ("∀∃→↔∧∨¬∂≤≥≠≪∈∉⊆∩∪∑∏∫•∞⊤⊥𝓝".indexOf(code[i]) !== -1) {
        out.push('<span class="lr-tok-op">' + esc(code[i]) + "</span>");
        i++;
        continue;
      }
      if (/[0-9]/.test(code[i]) && (i === 0 || !/[A-Za-z0-9_']/.test(code[i - 1]))) {
        var ns = i;
        while (i < n && /[0-9._]/.test(code[i])) i++;
        out.push('<span class="lr-tok-num">' + esc(code.slice(ns, i)) + "</span>");
        continue;
      }
      if (/[A-Za-z_ℕℤℝΘΠ𝒢𝒦α-ωΑ-Ω]/.test(code[i])) {
        var isStart = i;
        while (i < n && /[A-Za-z0-9_'.ℕℤℝΘΠ𝒢𝒦α-ωΑ-Ω⁻⁺]/.test(code[i])) {
          if (code[i] === "." && (i + 1 >= n || !/[A-Za-z_ℕℤℝ]/.test(code[i + 1]))) break;
          i++;
        }
        var tok = code.slice(isStart, i);
        if (LEAN_KEYWORDS.has(tok)) {
          out.push('<span class="lr-tok-kw">' + esc(tok) + "</span>");
        } else if (state.knownRefs.has(tok) && tok !== currentDeclName &&
                   (!currentDeclName || currentDeclName.split(".").pop() !== tok)) {
          var targetDecl = state.knownRefs.get(tok);
          out.push(
            '<button type="button" class="lr-tok-ref" data-follow-decl="' + esc(targetDecl) +
            '" title="Inspect ' + esc(targetDecl) + '">' + esc(tok) + "</button>"
          );
        } else if (LEAN_TYPES.has(tok) || LEAN_TYPES.has(tok.split(".")[0])) {
          out.push('<span class="lr-tok-type">' + esc(tok) + "</span>");
        } else {
          out.push(esc(tok));
        }
        continue;
      }
      out.push(codeGlyphs(esc(code[i])));
      i++;
    }
    return out.join("");
  }

  // Highlight matching trace/claim fragments inside a Lean signature or kernel type.
  // Normalizes whitespace, alternative spellings (↦/=>, 𝓝/nhds, fun/λ), and optional module prefixes
  // so fragments extracted by claims.py highlight cleanly in both source and kernel views.
  function highlightLeanWithTrace(code, currentDeclName, traceFragments) {
    if (!traceFragments || !traceFragments.length || !code) {
      return highlightLean(code, currentDeclName);
    }
    function buildFlatMap(str) {
      var chars = [];
      var starts = [];
      var ends = [];
      var i = 0;
      while (i < str.length) {
        if (/\s/.test(str[i])) { i++; continue; }
        if (str.slice(i, i + 4) === "fun " || (str.slice(i, i + 3) === "fun" && /\s/.test(str[i + 3] || ""))) {
          chars.push("λ"); starts.push(i); ends.push(i + 3); i += 3; continue;
        }
        if (str.slice(i, i + 2) === "=>") {
          chars.push("↦"); starts.push(i); ends.push(i + 2); i += 2; continue;
        }
        if (str.slice(i, i + 4) === "nhds" && (i === 0 || !/[\w.]/.test(str[i - 1])) && !/[\w']/.test(str[i + 4] || "")) {
          chars.push("𝓝"); starts.push(i); ends.push(i + 4); i += 4; continue;
        }
        chars.push(str[i]); starts.push(i); ends.push(i + 1); i++;
      }
      return { flat: chars.join(""), starts: starts, ends: ends };
    }
    function normalizeFragment(frag) {
      return String(frag || "")
        .replace(/=>/g, "↦")
        .replace(/\bnhds\b/g, "𝓝")
        .replace(/\bfun\s+/g, "λ")
        .replace(/\s+/g, "");
    }
    var fm = buildFlatMap(code);
    var ranges = [];
    traceFragments.forEach(function (frag) {
      if (!frag) return;
      var norm = normalizeFragment(frag);
      if (!norm) return;
      var pos = fm.flat.indexOf(norm);
      if (pos === -1) {
        // Retry with module prefixes stripped (e.g. MeasureTheory.Measure -> Measure),
        // preserving single-letter mathematical variables using dot notation (D.Countable, F.measure).
        var strippedFrag = norm.replace(/(?:[A-Z][A-Za-z0-9_]+\.)+(?=[A-Za-z_])/g, "");
        if (strippedFrag && strippedFrag !== norm) {
          pos = fm.flat.indexOf(strippedFrag);
          if (pos !== -1) norm = strippedFrag;
        }
      }
      if (pos !== -1) {
        ranges.push([fm.starts[pos], fm.ends[pos + norm.length - 1]]);
        return;
      }
      // Fallback: build prefix-stripped code index when code carries qualified names and fragment does not
      var strippedChars = [];
      var strippedStarts = [];
      var strippedEnds = [];
      var k = 0;
      while (k < fm.flat.length) {
        var rest = fm.flat.slice(k);
        var pm = /^(?:[A-Z][A-Za-z0-9_]+\.)+(?=[A-Za-z_])/.exec(rest);
        if (pm && (k === 0 || !/[A-Za-z0-9_.]/.test(fm.flat[k - 1]))) {
          k += pm[0].length;
          continue;
        }
        strippedChars.push(fm.flat[k]);
        strippedStarts.push(fm.starts[k]);
        strippedEnds.push(fm.ends[k]);
        k++;
      }
      var flatNoPref = strippedChars.join("");
      var noPrefFrag = norm.replace(/(?:[A-Z][A-Za-z0-9_]+\.)+(?=[A-Za-z_])/g, "");
      var pos2 = noPrefFrag ? flatNoPref.indexOf(noPrefFrag) : -1;
      if (pos2 !== -1) {
        ranges.push([strippedStarts[pos2], strippedEnds[pos2 + noPrefFrag.length - 1]]);
      }
    });
    if (!ranges.length) return highlightLean(code, currentDeclName);
    ranges.sort(function (a, b) { return a[0] - b[0]; });
    // Merge overlapping ranges
    var merged = [ranges[0]];
    for (var r = 1; r < ranges.length; r++) {
      var prev = merged[merged.length - 1];
      if (ranges[r][0] <= prev[1]) prev[1] = Math.max(prev[1], ranges[r][1]);
      else merged.push(ranges[r]);
    }
    var parts = [];
    var cursor = 0;
    merged.forEach(function (rng) {
      if (rng[0] > cursor) parts.push(highlightLean(code.slice(cursor, rng[0]), currentDeclName));
      parts.push('<mark class="lr-trace-hit">' + highlightLean(code.slice(rng[0], rng[1]), currentDeclName) + "</mark>");
      cursor = rng[1];
    });
    if (cursor < code.length) parts.push(highlightLean(code.slice(cursor), currentDeclName));
    return parts.join("");
  }

  function registerTrigger(itemId, btn) {
    if (!state.triggersById[itemId]) state.triggersById[itemId] = [];
    state.triggersById[itemId].push(btn);
  }

  function mappedDeclarationCount() {
    var counts = (state.corr && state.corr.counts) || {};
    if (typeof counts.mapped_declarations === "number") return counts.mapped_declarations;
    return Object.keys((state.corr && state.corr.declarations) || {}).length;
  }

  var REPLAY_FAIL = new Set(["fail", "failed", "error", "rejected", "not accepted", "mismatch", "mismatched", "stale", "corrupt", "invalid", "disagreement", "panic"]);
  var REPLAY_PARTIAL = new Set(["partial", "skipped", "did not run", "incomplete", "pending", "draft", "not_run", "missing"]);
  var REPLAY_STANDARD_STEPS = ["resolve_dependencies", "build_report", "check_axioms"];
  var REPLAY_TASK_FIELDS = new Set(["command", "exit", "report_sha256", "version", "sandboxed", "judgement", "steps", "judgements"]);
  var REPLAY_TASK_EXTRA_ALLOWED = new Set(["command", "exit", "report_sha256", "version", "sandboxed", "judgement", "steps", "judgements", "status", "axioms", "runner", "date", "note"]);
  var REPLAY_PARANOID_CHECKERS = ["Lean default", "Lean paranoid", "con-leche", "con-ron", "lean4lean", "nanoda"];
  var NANODA_REQUIRED_FIELDS = [
    "command", "version", "binary_sha256", "sandboxed", "inputs_sha256", "standard_sha256",
    "export", "report_sha256", "exit", "elapsed_ms", "status", "reason", "diagnostic",
    "checked", "skipped_axioms", "config_sha256", "timeout_seconds", "memory_mib"
  ];
  var NANODA_REQUIRED_SET = new Set(NANODA_REQUIRED_FIELDS);
  var NANODA_BINARY_SHA = "5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe";
  var NANODA_CONFIG_SHA = "8b3a02319e6473c2710fbe967e76e5f6f32777c8c32cb14380b91984e750db49";
  var NANODA_VERSION = "0.4.31";
  var NANODA_COMMAND = "/nanoda /config.json";
  var NANODA_INCONCLUSIVE_REASONS = new Set(["unavailable", "timeout", "resource"]);
  var NANODA_INCONCLUSIVE_TRIPLES = new Set([
    "timeout|time-limit|124",
    "resource|allocation-failed|-6",
    "resource|allocation-failed|134",
    "unavailable|cannot-execute|126",
    "unavailable|checker-unavailable|127",
    "unavailable|cannot-execute|1",
    "unavailable|checker-unavailable|1"
  ]);
  var NANODA_INCONCLUSIVE_EXITS = new Set([124, -6, 134, 126, 127, 1]);
  var NANODA_FAIL_REASONS = new Set(["rejected", "disagreement", "panic", "error", "failed", "mismatch", "stale", "invalid"]);
  var SAFE_JSON_FILE = /^[a-z0-9][a-z0-9_.-]*\.json$/;
  var SAFE_REL_DIR = /^(?:\.\.\/|[a-z0-9_.-]+\/)*$/i;
  var SHA64_HEX = /^[0-9a-f]{64}$/;

  function isStrictInt(v) {
    return typeof v === "number" && Number.isInteger(v);
  }

  function isSha64(v) {
    return typeof v === "string" && SHA64_HEX.test(v);
  }

  function nanodaReasonText(reason) {
    if (reason === "accepted") return "accepted";
    if (reason === "unavailable") return "checker unavailable";
    if (reason === "timeout") return "timeout";
    if (reason === "resource") return "resource limit";
    return reason || "";
  }

  function resolveVerificationSibling(filename) {
    if (!filename || !SAFE_JSON_FILE.test(filename)) return null;
    var base = String(state.verificationUrl || "");
    var slash = base.lastIndexOf("/");
    var dir = slash >= 0 ? base.slice(0, slash + 1) : "";
    if (!SAFE_REL_DIR.test(dir)) return null;
    return dir + filename;
  }

  function checkReplaySteps(steps) {
    if (steps === undefined || steps === null) return { fail: false, missing: true };
    if (typeof steps !== "object" || Array.isArray(steps)) return { fail: true, missing: false };
    var keys = Object.keys(steps);
    for (var i = 0; i < keys.length; i++) {
      if (REPLAY_STANDARD_STEPS.indexOf(keys[i]) === -1) return { fail: true, missing: false };
    }
    var fail = false;
    var missing = false;
    for (var j = 0; j < REPLAY_STANDARD_STEPS.length; j++) {
      var name = REPLAY_STANDARD_STEPS[j];
      if (!Object.prototype.hasOwnProperty.call(steps, name) || steps[name] === null || steps[name] === undefined) {
        missing = true;
        continue;
      }
      var val = String(steps[name]).trim().toLowerCase();
      if (val === "success") continue;
      if (!val || REPLAY_PARTIAL.has(val)) missing = true;
      else fail = true;
    }
    return { fail: fail, missing: missing };
  }

  function checkTaskRow(task, expectedCheckers, entry) {
    var judgements = {};
    if (!entry || typeof entry !== "object" || Array.isArray(entry) || !Object.keys(entry).length) {
      return { status: "pending", judgements: judgements, reportSha: null };
    }
    var fail = false;
    var missing = false;
    var keys = Object.keys(entry);
    for (var ki = 0; ki < keys.length; ki++) {
      if (!REPLAY_TASK_EXTRA_ALLOWED.has(keys[ki])) fail = true;
      else if (!REPLAY_TASK_FIELDS.has(keys[ki])) missing = true;
    }
    var explicit = String(entry.status || "").trim().toLowerCase();
    if (REPLAY_FAIL.has(explicit)) fail = true;
    else if (REPLAY_PARTIAL.has(explicit)) missing = true;

    if (entry.command === undefined || entry.command === null) missing = true;
    else if (entry.command !== "pixi run --locked " + task) fail = true;

    if (entry.version === undefined || entry.version === null) missing = true;
    else if (entry.version !== "0.1.0") fail = true;

    if (entry.sandboxed === false) fail = true;
    else if (entry.sandboxed !== true) {
      if (entry.sandboxed === undefined || entry.sandboxed === null) missing = true;
      else fail = true;
    }

    if (entry.exit === undefined || entry.exit === null) missing = true;
    else if (!isStrictInt(entry.exit) || entry.exit !== 0) fail = true;

    if (entry.judgement === undefined || entry.judgement === null) missing = true;
    else if (entry.judgement !== "accepted") fail = true;

    if (entry.axioms !== undefined && entry.axioms !== null && String(entry.axioms).trim().toLowerCase() !== "success") {
      fail = true;
    }

    var reportSha = null;
    if (entry.report_sha256 === undefined || entry.report_sha256 === null) missing = true;
    else if (isSha64(entry.report_sha256)) reportSha = entry.report_sha256;
    else fail = true;

    var stepRes = checkReplaySteps(entry.steps);
    if (stepRes.fail) fail = true;
    if (stepRes.missing) missing = true;

    if (entry.judgements === undefined || entry.judgements === null) {
      missing = true;
    } else if (typeof entry.judgements !== "object" || Array.isArray(entry.judgements)) {
      fail = true;
    } else {
      var names = Object.keys(entry.judgements);
      for (var i = 0; i < names.length; i++) {
        var prog = names[i];
        var v = String(entry.judgements[prog] || "").trim();
        var vLow = v.toLowerCase();
        judgements[prog] = v;
        if (expectedCheckers.indexOf(prog) === -1) fail = true;
        else if (REPLAY_FAIL.has(vLow)) fail = true;
        else if (vLow !== "success") missing = true;
      }
      for (var ei = 0; ei < expectedCheckers.length; ei++) {
        if (!Object.prototype.hasOwnProperty.call(judgements, expectedCheckers[ei])) missing = true;
      }
    }

    var status = fail ? "failed" : (missing ? "partial" : "passed");
    return { status: status, judgements: judgements, reportSha: reportSha };
  }

  function standardRowsMatch(a, b) {
    if (!a || !b || typeof a !== "object" || typeof b !== "object") return false;
    if (a.command !== b.command || a.version !== b.version || a.sandboxed !== b.sandboxed || a.exit !== b.exit || a.judgement !== b.judgement || a.report_sha256 !== b.report_sha256) {
      return false;
    }
    if (!a.steps || !b.steps || !a.judgements || !b.judgements) return false;
    for (var i = 0; i < REPLAY_STANDARD_STEPS.length; i++) {
      var k = REPLAY_STANDARD_STEPS[i];
      if (a.steps[k] !== b.steps[k]) return false;
    }
    if (Object.keys(a.steps).length !== Object.keys(b.steps).length) return false;
    if (a.judgements["Lean default"] !== b.judgements["Lean default"]) return false;
    if (Object.keys(a.judgements).length !== Object.keys(b.judgements).length) return false;
    return true;
  }

  function isValidSkippedAxioms(val) {
    if (!Array.isArray(val)) return false;
    if (val.length === 0) return true;
    return val.length === 1 && val[0] === "sorryAx";
  }

  function checkNanodaRow(entry, priorInputsSha, stdReportSha) {
    if (!entry || typeof entry !== "object" || Array.isArray(entry) || !Object.keys(entry).length) {
      return { status: "pending", reason: null };
    }
    var fail = false;
    var missing = false;
    if (Object.prototype.hasOwnProperty.call(entry, "lake")) fail = true;
    var entryKeys = Object.keys(entry);
    for (var ki = 0; ki < entryKeys.length; ki++) {
      if (!NANODA_REQUIRED_SET.has(entryKeys[ki])) fail = true;
    }
    for (var ri = 0; ri < NANODA_REQUIRED_FIELDS.length; ri++) {
      if (!Object.prototype.hasOwnProperty.call(entry, NANODA_REQUIRED_FIELDS[ri])) missing = true;
    }

    var nStatus = String(entry.status || "").trim().toLowerCase();
    var nReason = String(entry.reason || "").trim().toLowerCase();
    if (entry.status !== undefined && entry.status !== null && typeof entry.status !== "string") fail = true;
    if (entry.reason !== undefined && entry.reason !== null && typeof entry.reason !== "string") fail = true;
    var diag = typeof entry.diagnostic === "string" ? entry.diagnostic : null;
    if (entry.diagnostic !== undefined && entry.diagnostic !== null && typeof entry.diagnostic !== "string") fail = true;
    var diagLow = diag ? diag.trim().toLowerCase() : "";

    if (entry.sandboxed === false) fail = true;
    else if (entry.sandboxed !== true) {
      if (entry.sandboxed === undefined || entry.sandboxed === null) missing = true;
      else fail = true;
    }

    if (entry.command === undefined || entry.command === null) missing = true;
    else if (entry.command !== NANODA_COMMAND) fail = true;

    if (entry.config_sha256 === undefined || entry.config_sha256 === null) missing = true;
    else if (entry.config_sha256 !== NANODA_CONFIG_SHA) fail = true;

    var unavailable = nStatus === "inconclusive" && nReason === "unavailable";
    var missingChecker = unavailable && diag === "checker-unavailable" && entry.binary_sha256 === null;
    if (missingChecker) {
      if (Object.prototype.hasOwnProperty.call(entry, "version") && entry.version !== null) fail = true;
    } else {
      if (Object.prototype.hasOwnProperty.call(entry, "binary_sha256")) {
        if (entry.binary_sha256 !== NANODA_BINARY_SHA) fail = true;
      } else {
        missing = true;
      }
      if (Object.prototype.hasOwnProperty.call(entry, "version")) {
        if (entry.version !== NANODA_VERSION) fail = true;
      } else {
        missing = true;
      }
    }

    var exitInt = null;
    if (entry.exit === undefined || entry.exit === null) missing = true;
    else if (isStrictInt(entry.exit)) exitInt = entry.exit;
    else fail = true;

    if (entry.elapsed_ms === undefined || entry.elapsed_ms === null) missing = true;
    else if (!isStrictInt(entry.elapsed_ms) || entry.elapsed_ms < 0) fail = true;

    if (entry.timeout_seconds === undefined || entry.timeout_seconds === null) missing = true;
    else if (!isStrictInt(entry.timeout_seconds) || entry.timeout_seconds <= 0) fail = true;

    if (entry.memory_mib === undefined || entry.memory_mib === null) missing = true;
    else if (!isStrictInt(entry.memory_mib) || entry.memory_mib <= 0) fail = true;

    if (entry.report_sha256 === undefined || entry.report_sha256 === null) missing = true;
    else if (!isSha64(entry.report_sha256)) fail = true;
    else if (stdReportSha && entry.report_sha256 === stdReportSha) fail = true;

    if (entry.inputs_sha256 === undefined || entry.inputs_sha256 === null) missing = true;
    else if (!isSha64(entry.inputs_sha256)) fail = true;
    else if (priorInputsSha && entry.inputs_sha256 !== priorInputsSha) fail = true;

    if (entry.standard_sha256 === undefined || entry.standard_sha256 === null) missing = true;
    else if (!isSha64(entry.standard_sha256)) fail = true;
    else if (stdReportSha && entry.standard_sha256 !== stdReportSha) fail = true;

    var expDecls = null;
    if (entry.export === undefined || entry.export === null) {
      missing = true;
    } else if (typeof entry.export !== "object" || Array.isArray(entry.export)) {
      fail = true;
    } else {
      var expKeys = Object.keys(entry.export);
      for (var ek = 0; ek < expKeys.length; ek++) {
        if (expKeys[ek] !== "bytes" && expKeys[ek] !== "declarations" && expKeys[ek] !== "sha256" && expKeys[ek] !== "after_sha256") {
          fail = true;
        }
      }
      var eSha = entry.export.sha256;
      var eAfter = entry.export.after_sha256;
      var eBytes = entry.export.bytes;
      var eDecls = entry.export.declarations;
      if (eSha === undefined || eSha === null || eAfter === undefined || eAfter === null || eBytes === undefined || eBytes === null || eDecls === undefined || eDecls === null) {
        missing = true;
      } else {
        if (!isSha64(eSha) || !isSha64(eAfter) || eSha !== eAfter) fail = true;
        if (!isStrictInt(eBytes) || eBytes <= 0 || !isStrictInt(eDecls) || eDecls <= 0 || eBytes <= eDecls) fail = true;
        else expDecls = eDecls;
      }
    }

    var skipped = entry.skipped_axioms;
    if (skipped === undefined || skipped === null) missing = true;
    else if (!isValidSkippedAxioms(skipped)) fail = true;

    if (diag === null || !diag.trim()) missing = true;

    if (nStatus === "passed") {
      if (entry.status !== "passed") fail = true;
      if (!nReason) missing = true;
      else if (entry.reason !== "accepted") fail = true;
      if (exitInt !== null && exitInt !== 0) fail = true;
      if (entry.checked === undefined || entry.checked === null) {
        missing = true;
      } else if (!isStrictInt(entry.checked) || entry.checked <= 0) {
        fail = true;
      } else if (expDecls !== null && Array.isArray(skipped) && entry.checked + skipped.length !== expDecls) {
        fail = true;
      }
      if (diag !== null && Array.isArray(skipped)) {
        var expectedDiag = skipped.length ? "skipped-sorryAx-declaration" : "success";
        if (diag !== expectedDiag) fail = true;
      }
    } else if (nStatus === "inconclusive") {
      if (entry.status !== "inconclusive") fail = true;
      if (!nReason) missing = true;
      else if (!NANODA_INCONCLUSIVE_REASONS.has(entry.reason)) fail = true;
      if (entry.checked !== undefined && entry.checked !== null) fail = true;
      if (exitInt !== null && !NANODA_INCONCLUSIVE_EXITS.has(exitInt)) fail = true;
      if (nReason && diag !== null && exitInt !== null) {
        if (!NANODA_INCONCLUSIVE_TRIPLES.has(nReason + "|" + diag + "|" + exitInt)) fail = true;
      } else if (REPLAY_FAIL.has(diagLow)) {
        fail = true;
      }
      if (nReason === "timeout" && isStrictInt(entry.elapsed_ms) && isStrictInt(entry.timeout_seconds) && entry.elapsed_ms < entry.timeout_seconds * 1000) {
        fail = true;
      }
    } else if (REPLAY_FAIL.has(nStatus) || NANODA_FAIL_REASONS.has(nReason)) {
      fail = true;
    } else {
      missing = true;
    }

    var status = "partial";
    if (fail) status = "failed";
    else if (!nStatus) status = "partial";
    else if (missing) status = "partial";
    else if (nStatus === "inconclusive" && NANODA_INCONCLUSIVE_REASONS.has(nReason)) status = "inconclusive";
    else if (nStatus === "passed" && nReason === "accepted") status = "passed";

    var exposedReason = null;
    if (status === "passed" || status === "inconclusive") exposedReason = nReason || null;
    else if (status === "failed" && nReason && nReason !== "accepted") exposedReason = nReason;

    return { status: status, reason: exposedReason };
  }

  function replaySummary() {
    var raw =
      (state.verification && state.verification.checks && state.verification.checks.replay) ||
      (state.corr && state.corr.lean && state.corr.lean.replay) ||
      (state.corr && state.corr.replay) ||
      null;
    if (!raw || typeof raw !== "object") return null;

    var draftFlag = Boolean(raw.partial || raw.draft);
    var rawSchema = String(raw.schema || "").trim();
    var schemaInvalid = Boolean(rawSchema && rawSchema !== "lean-replay/v1" && rawSchema !== "lean-replay/v2");
    var rawPrior = raw.prior && typeof raw.prior === "object" ? raw.prior : null;
    var kernels = rawPrior && rawPrior.kernels && typeof rawPrior.kernels === "object" ? rawPrior.kernels : {};
    var isV2 =
      String((rawPrior && rawPrior.schema) || "").trim() === "lean-multi-kernel/v2" ||
      rawSchema === "lean-replay/v2" ||
      Object.prototype.hasOwnProperty.call(kernels, "nanoda");
    var replayMode = isV2 ? "nanoda" : "multi-kernel";

    var rawStd = raw.standard && typeof raw.standard === "object" ? raw.standard : null;
    var stdRes = checkTaskRow("kernels", ["Lean default"], rawStd);
    var stdStatus = stdRes.status;
    if (stdStatus === "pending" && draftFlag) stdStatus = "partial";
    if (schemaInvalid) stdStatus = "failed";
    var stdJudgements = stdRes.judgements;
    var stdList = Object.keys(stdJudgements);
    var stdLabel = stdStatus === "passed"
      ? "Passed (" + stdList.join(", ") + ")"
      : stdStatus === "failed"
        ? "Failed"
        : stdStatus === "partial"
          ? "Partial"
          : "Pending";

    var checkers = {};
    var checkerList = [];
    var priorFail = schemaInvalid;
    var priorPartial = draftFlag;
    var priorFilename = null;
    var priorSha = null;
    var priorInputsSha = null;
    var nanodaReason = null;
    var priorStatus = "pending";
    var priorLabel = "Pending";

    if (rawPrior) {
      if (rawPrior.filename && SAFE_JSON_FILE.test(String(rawPrior.filename))) {
        priorFilename = String(rawPrior.filename);
      }
      if (isSha64(rawPrior.sha256)) {
        priorSha = rawPrior.sha256;
      }
      if (isSha64(rawPrior.inputs_sha256)) {
        priorInputsSha = rawPrior.inputs_sha256;
      }
      var pExplicit = String(rawPrior.status || "").trim().toLowerCase();
      if (REPLAY_FAIL.has(pExplicit) || rawPrior.sandboxed === false) priorFail = true;
      if (rawPrior.axioms !== undefined && String(rawPrior.axioms).trim().toLowerCase() !== "success") priorFail = true;
      if (REPLAY_PARTIAL.has(pExplicit) || rawPrior.partial || rawPrior.draft) priorPartial = true;

      if (isV2) {
        var kKeys = Object.keys(kernels);
        for (var ki = 0; ki < kKeys.length; ki++) {
          if (kKeys[ki] !== "kernels" && kKeys[ki] !== "nanoda") priorFail = true;
        }
        var priorStdRes = checkTaskRow("kernels", ["Lean default"], kernels.kernels);
        if (priorStdRes.status === "failed") priorFail = true;
        else if (priorStdRes.status !== "passed") priorPartial = true;

        if (stdStatus === "passed" && priorStdRes.status === "passed") {
          if (!standardRowsMatch(rawStd, kernels.kernels)) priorFail = true;
        } else if (stdRes.reportSha && priorStdRes.reportSha && stdRes.reportSha !== priorStdRes.reportSha) {
          priorFail = true;
        } else if (stdStatus === "failed") {
          priorFail = true;
        } else if (stdStatus !== "passed") {
          priorPartial = true;
        }

        var expectedStdSha = (stdRes.reportSha && stdRes.reportSha === priorStdRes.reportSha)
          ? stdRes.reportSha
          : (priorStdRes.reportSha || stdRes.reportSha);
        var nanodaRes = checkNanodaRow(kernels.nanoda, priorInputsSha, expectedStdSha);
        nanodaReason = nanodaRes.reason;
        if (nanodaRes.status === "failed") priorFail = true;
        else if (nanodaRes.status === "partial" || nanodaRes.status === "pending") priorPartial = true;

        if (priorFail) {
          priorStatus = "failed";
        } else if (nanodaRes.status === "pending" && !priorPartial) {
          priorStatus = "pending";
        } else if (priorPartial || !priorFilename || !priorSha || !priorInputsSha) {
          priorStatus = "partial";
        } else if (nanodaRes.status === "inconclusive") {
          priorStatus = "inconclusive";
        } else if (nanodaRes.status === "passed") {
          priorStatus = "passed";
        } else {
          priorStatus = "partial";
        }

        if (priorStatus === "partial" || priorStatus === "pending") nanodaReason = null;
        if (priorStatus === "failed" && nanodaReason === "accepted") nanodaReason = null;

        if (priorStatus === "passed") {
          checkers.nanoda = "passed (accepted)";
          priorLabel = "Passed (Nanoda accepted)";
        } else if (priorStatus === "inconclusive") {
          checkers.nanoda = "inconclusive (" + nanodaReasonText(nanodaReason) + ")";
          priorLabel = "Inconclusive (" + nanodaReasonText(nanodaReason) + ")";
        } else if (priorStatus === "failed") {
          checkers.nanoda = nanodaReason ? "failed (" + nanodaReasonText(nanodaReason) + ")" : "failed (invalid or contradictory evidence)";
          priorLabel = nanodaReason ? "Failed (" + nanodaReasonText(nanodaReason) + ")" : "Failed";
        } else if (priorStatus === "partial") {
          checkers.nanoda = "partial (incomplete evidence)";
          priorLabel = "Partial";
        } else {
          priorLabel = "Pending";
        }
        checkerList = Object.keys(checkers);
      } else {
        var v1Keys = Object.keys(kernels);
        for (var vi = 0; vi < v1Keys.length; vi++) {
          if (v1Keys[vi] !== "kernels" && v1Keys[vi] !== "kernels-paranoid") priorFail = true;
        }
        var priorV1StdSha = null;
        if (Object.prototype.hasOwnProperty.call(kernels, "kernels")) {
          var v1Std = checkTaskRow("kernels", ["Lean default"], kernels.kernels);
          if (v1Std.status === "failed") priorFail = true;
          else if (v1Std.status !== "passed") priorPartial = true;
          priorV1StdSha = v1Std.reportSha;
          Object.keys(v1Std.judgements).forEach(function (prog) {
            if (!Object.prototype.hasOwnProperty.call(checkers, prog) || String(checkers[prog]).toLowerCase() === "success") {
              checkers[prog] = v1Std.judgements[prog];
            }
          });
        } else {
          priorPartial = true;
        }
        if (Object.prototype.hasOwnProperty.call(kernels, "kernels-paranoid")) {
          var v1Par = checkTaskRow("kernels-paranoid", REPLAY_PARANOID_CHECKERS, kernels["kernels-paranoid"]);
          if (v1Par.status === "failed") priorFail = true;
          else if (v1Par.status !== "passed") priorPartial = true;
          if (priorV1StdSha && v1Par.reportSha && v1Par.reportSha === priorV1StdSha) priorFail = true;
          Object.keys(v1Par.judgements).forEach(function (prog) {
            if (!Object.prototype.hasOwnProperty.call(checkers, prog) || String(checkers[prog]).toLowerCase() === "success") {
              checkers[prog] = v1Par.judgements[prog];
            }
          });
        } else {
          priorPartial = true;
        }
        checkerList = Object.keys(checkers);

        if (priorFail) priorStatus = "failed";
        else if (!checkerList.length) priorStatus = priorPartial ? "partial" : "pending";
        else if (priorPartial || !priorFilename || !priorSha || !priorInputsSha || checkerList.length < REPLAY_PARANOID_CHECKERS.length) priorStatus = "partial";
        else priorStatus = "passed";

        priorLabel = priorStatus === "passed"
          ? "Passed (" + checkerList.length + " checkers)"
          : priorStatus === "failed"
            ? "Failed"
            : priorStatus === "partial"
              ? "Partial"
              : "Pending";
      }
    } else {
      priorStatus = schemaInvalid ? "failed" : (priorPartial ? "partial" : "pending");
      priorLabel = priorStatus === "failed" ? "Failed" : (priorStatus === "partial" ? "Partial" : "Pending");
    }

    return {
      mode: replayMode,
      toolchain: raw.toolchain || (state.corr && state.corr.lean && state.corr.lean.toolchain) || "",
      scope: raw.scope && typeof raw.scope === "object" ? raw.scope : null,
      prior: {
        mode: replayMode,
        status: priorStatus,
        label: priorLabel,
        reason: isV2 ? nanodaReason : null,
        filename: priorFilename,
        href: priorFilename && priorSha ? resolveVerificationSibling(priorFilename) : null,
        checkers: checkers,
        checkerList: checkerList,
        hasInputsBinding: Boolean(priorInputsSha)
      },
      standard: {
        status: stdStatus,
        label: stdLabel,
        judgements: stdJudgements,
        checkerList: stdList
      }
    };
  }

  function syncOfflineReplayGuide(replay) {
    if (!replay) return;
    var el = document.querySelector('.lr-offline-replay[data-offline-replay-guide="1"]');
    if (!el) return;
    var reportHref = replay.prior.href || "verification/multi-kernel.json";
    el.setAttribute("data-replay-mode", replay.mode);
    if (replay.mode === "nanoda") {
      var nanodaNote = replay.prior.status === "inconclusive"
        ? " (not counted as passed; documented inconclusive outcomes do not block standard verification)"
        : replay.prior.status === "failed"
          ? " (requires investigation before sign-off)"
          : "";
      el.innerHTML =
        "<strong>Kernel replay records.</strong> " +
        'The bundled <a href="' + esc(reportHref) + '">standard + Nanoda replay report (JSON)</a> ' +
        "records the standard replay of the recipient archive (" + esc(replay.standard.label) + ") " +
        "and the separate Nanoda attempt (" + esc(replay.prior.label) + esc(nanodaNote) + ") on these proof inputs. " +
        "Under the separate routine CI policy, automated builds check that recorded report against the distributed proof sources and run only one standard Lean kernel replay.";
    } else {
      el.innerHTML =
        "<strong>Kernel replay records.</strong> " +
        'The bundled <a href="' + esc(reportHref) + '">full multi-kernel replay report (JSON)</a> ' +
        "records the historical multi-kernel suite (" + esc(replay.prior.label) + ") for these proof inputs " +
        "alongside the standard replay of the recipient archive (" + esc(replay.standard.label) + "). " +
        "Under the separate routine CI policy, automated builds check that recorded report against the distributed proof sources and run only one standard Lean kernel replay.";
    }
  }

  function buildTopBar() {
    var meta = document.querySelector(".reading-meta");
    if (!meta) return;
    var anchorAfter = document.querySelector(".lr-offline-guide") || meta;
    var lean = state.corr.lean || {};
    var counts = state.corr.counts || {};
    var mapping = state.corr.mapping || {};
    var version = (lean.toolchain || "lean4:v4.37.1").split(":").pop().replace(/^v/, "");

    var bar = document.createElement("section");
    bar.className = "lr-bar";
    bar.setAttribute("aria-label", "Lean formalization status");

    var summaryParts = [];
    if (counts.verified_records !== undefined) summaryParts.push(plural(counts.verified_records, "verified record"));
    if (counts.definitions) summaryParts.push(plural(counts.definitions, "definition"));
    if (counts.assumptions) summaryParts.push(plural(counts.assumptions, "assumption"));
    if (counts.excluded) summaryParts.push(plural(counts.excluded, "excluded item"));
    if (counts.displays_without_separate_proof) summaryParts.push(plural(counts.displays_without_separate_proof, "alternate-route display"));
    if (counts.passages) summaryParts.push(plural(counts.passages, "unnumbered passage"));
    var mappedCount = mappedDeclarationCount();
    if (lean.declarations) {
      if (mappedCount > 0 && mappedCount !== lean.declarations) {
        summaryParts.push(mappedCount.toLocaleString() + " mapped declarations");
        summaryParts.push(lean.declarations.toLocaleString() + " audited project declarations");
      } else {
        summaryParts.push(lean.declarations.toLocaleString() + " audited declarations");
      }
    } else if (mappedCount > 0) {
      summaryParts.push(mappedCount.toLocaleString() + " mapped declarations");
    }

    var hasProse = state.itemOrder.some(function (id) {
      var it = state.itemsById[id];
      var a = itemReadingAnchor(it);
      if (!a) return false;
      var el = document.getElementById(a);
      return el && (el.classList.contains("ltx_para") || el.classList.contains("ltx_p") || el.tagName === "MAIN" || (el.tagName === "FIGCAPTION" && !(itemEditionInfo(it, state.edition) || {}).label && it.kind !== "figure" && it.kind !== "table"));
    });

    // Highlight items with checked explanations in quick-jump strip, or headline theorems if none have traces yet
    var explained = state.itemOrder.filter(function (id) {
      return Boolean(state.itemsById[id].explanation);
    });
    var featured = [];
    var featuredTitle = "Guided examples:";
    if (state.itemsById["SC-010"]) featured.push("SC-010");
    explained.forEach(function (id) {
      if (id !== "SC-010-a" && id !== "SC-010-b" && featured.indexOf(id) === -1) featured.push(id);
    });
    if (state.itemsById["SC-019"] && featured.indexOf("SC-019") === -1) featured.push("SC-019");
    if (!featured.length) {
      featuredTitle = "Key results:";
      state.itemOrder.forEach(function (id) {
        var it = state.itemsById[id];
        if (!it || it.parent) return;
        if ((it.kind === "theorem" || it.kind === "proposition") && featured.length < 6) featured.push(id);
      });
    }

    var eds = availableEditions();
    var edNames = eds.map(editionName);
    var sampleHints = sampleLookupExamples();
    var lookupPlaceholder = (edNames.length > 1 ? "Any edition (" + edNames.join(" / ") + ")" : "Printed number or ID") +
      (sampleHints.length ? ", e.g. " + sampleHints.join(", ") : "") + "…";

    var replay = replaySummary();
    syncOfflineReplayGuide(replay);
    var replayBarHtml = "";
    if (replay) {
      if (replay.mode === "nanoda") {
        var stTextV2 = "Standard replay of the recipient archive (single kernel): " + replay.standard.label;
        var naText = "Nanoda attempt: " + replay.prior.label;
        replayBarHtml =
          '<span class="lr-bar-counts" data-replay-summary="1" data-replay-mode="nanoda">' +
          '<span data-replay-role="routine-standard-kernel" data-replay-status="' + esc(replay.standard.status) + '">' +
          esc(stTextV2) + "</span> · " +
          '<span data-replay-role="prior-multi-kernel" data-replay-status="' + esc(replay.prior.status) + '">' +
          esc(naText) +
          (replay.prior.href ? ' (<a href="' + esc(replay.prior.href) + '">replay JSON</a>)' : "") +
          "</span> · Routine CI: standard replay only</span>";
      } else {
        var prText = "Full multi-kernel replay (once per proof-input set): " + replay.prior.label;
        var stText = "Standard replay of the recipient archive (single kernel): " + replay.standard.label;
        replayBarHtml =
          '<span class="lr-bar-counts" data-replay-summary="1" data-replay-mode="multi-kernel">' +
          '<span data-replay-role="prior-multi-kernel" data-replay-status="' + esc(replay.prior.status) + '">' +
          esc(prText) +
          (replay.prior.href ? ' (<a href="' + esc(replay.prior.href) + '">multi-kernel JSON</a>)' : "") +
          "</span> · " +
          '<span data-replay-role="routine-standard-kernel" data-replay-status="' + esc(replay.standard.status) + '">' +
          esc(stText) + "</span></span>";
      }
    }

    var html =
      '<div class="lr-bar-summary">' +
      '<span class="lr-bar-badge">' + ICON_CHECK + "Lean " + esc(version) +
      (mapping.edition ? " · " + esc(mapping.edition) : "") + "</span>" +
      (mapping.claims && mapping.claims.state === "draft"
        ? '<span class="lr-role-tag lr-role-tag--special">Draft claims</span>'
        : "") +
      '<span class="lr-bar-counts">' + esc(summaryParts.join(" · ")) + "</span>" +
      replayBarHtml +
      (mapping.withheld_texts ? '<span class="lr-bar-counts">Preview: ' + esc(mapping.withheld_texts) +
        " short texts are still being edited and are left out.</span>" : "") +
      "</div>" +
      '<div class="lr-bar-actions">';

    if (hasProse) {
      html +=
        '<button type="button" class="lr-bar-btn lr-bar-btn--secondary" id="lr-toggle-prose" aria-pressed="false">' +
        "Show prose markers</button>";
    }

    html +=
      '<button type="button" class="lr-bar-btn" id="lr-open-index" aria-controls="lean-inspector">' +
      "Verification index (" + state.itemOrder.length + ")</button>" +
      "</div>";

    html +=
      '<form class="lr-lookup-form" id="lr-quick-lookup-form" role="search" aria-label="Look up a printed result across editions">' +
      '<label class="lr-lookup-label" for="lr-quick-lookup">Find printed citation:</label>' +
      '<input id="lr-quick-lookup" class="lr-lookup-input" type="search" placeholder="' + esc(lookupPlaceholder) + '">' +
      '<button type="submit" class="lr-bar-btn">Find</button>' +
      "</form>";

    if (featured.length) {
      html += '<div class="lr-preview-strip"><strong>' + esc(featuredTitle) + "</strong>";
      featured.slice(0, 6).forEach(function (fid) {
        var fe = state.itemsById[fid];
        if (!fe) return;
        var extra = fe.status === "assumption" ? " lr-quick-btn--assumption" :
          fe.status === "definition" ? " lr-quick-btn--definition" :
          fe.status === "not-separate" || fe.status === "not-formalized" ? " lr-quick-btn--alternate" : "";
        html +=
          '<button type="button" class="lr-quick-btn' + extra + '" data-open-item="' + esc(fid) + '">' +
          esc(itemLabel(fe)) + "</button>";
      });
      html += "</div>";
    }

    bar.innerHTML = html;
    anchorAfter.insertAdjacentElement("afterend", bar);

    var indexBtn = bar.querySelector("#lr-open-index");
    if (indexBtn) {
      indexBtn.addEventListener("click", function () { openIndex(indexBtn, { query: "", tab: "items", filter: "all" }); });
    }
    var lookupForm = bar.querySelector("#lr-quick-lookup-form");
    var lookupInput = bar.querySelector("#lr-quick-lookup");
    if (lookupForm && lookupInput) {
      lookupForm.addEventListener("submit", function (ev) {
        ev.preventDefault();
        openIndex(lookupInput, { pushHistory: true, query: lookupInput.value.trim(), tab: "items", filter: "all" });
        var panelSearch = state.panelBodyEl && state.panelBodyEl.querySelector("#lr-index-search");
        if (panelSearch) panelSearch.focus();
      });
    }
    var proseBtn = bar.querySelector("#lr-toggle-prose");
    if (proseBtn) {
      proseBtn.addEventListener("click", function () {
        var on = document.body.classList.toggle("lr-show-prose");
        proseBtn.setAttribute("aria-pressed", on ? "true" : "false");
        announce(on ? "Prose claim markers shown." : "Prose claim markers hidden.");
      });
    }
    bar.querySelectorAll("[data-open-item]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var id = btn.getAttribute("data-open-item");
        openItem(id, { opener: btn, scrollToPaper: true, resetTrail: true, pushHistory: true });
      });
    });
  }

  function attachPaperTriggers() {
    state.itemOrder.forEach(function (id) {
      var item = state.itemsById[id];
      var anchorId = itemReadingAnchor(item);
      if (!anchorId) return;
      var target = document.getElementById(anchorId);
      if (!target) return;

      var containerId = itemReadingContainer(item);
      var containerEl = containerId ? document.getElementById(containerId) : null;
      var sm = statusMeta(item);
      var label = itemLabel(item);

      state.domById[id] = target;
      target.setAttribute("data-lean-item", id);

      // Case A: Standing assumption (anchor is dt inside dl.ltx_description, or dl itself)
      var dlEl = (target.tagName === "DL" && target.classList.contains("ltx_description"))
        ? target
        : (containerEl && containerEl.tagName === "DL" && containerEl.classList.contains("ltx_description"))
          ? containerEl
          : target.closest("dl.ltx_description");
      if (dlEl && item.status === "assumption") {
        var wrap = document.createElement("div");
        wrap.className = "lr-assumption-block";
        wrap.setAttribute("data-lean-wrapper", id);

        var header = document.createElement("div");
        header.className = "lr-assumption-header";

        var labelSpan = document.createElement("span");
        labelSpan.textContent = label;
        header.appendChild(labelSpan);

        var abtn = document.createElement("button");
        abtn.type = "button";
        abtn.className = "lr-trigger " + sm.triggerClass;
        abtn.setAttribute("aria-expanded", "false");
        abtn.setAttribute("aria-controls", "lean-inspector");
        abtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        abtn.innerHTML = sm.icon + "<span>" + esc(sm.buttonLabel) + "</span>";
        abtn.addEventListener("click", function () {
          openItem(id, { opener: abtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        header.appendChild(abtn);
        registerTrigger(id, abtn);

        dlEl.parentNode.insertBefore(wrap, dlEl);
        wrap.appendChild(header);
        wrap.appendChild(dlEl);
        state.domById[id] = wrap;
        return;
      }

      // Case B: Numbered display equation (table.ltx_equation, table.ltx_equationgroup, or tr.ltx_equation)
      if ((target.tagName === "TABLE" && (target.classList.contains("ltx_equation") || target.classList.contains("ltx_equationgroup"))) ||
          (target.tagName === "TR" && target.classList.contains("ltx_equation"))) {
        var scrollParent = target.closest(".scroll-block") || (target.tagName === "TR" ? target.closest("table") : target) || target;
        var eqBar = document.createElement("div");
        eqBar.className = "lr-equation-bar";

        if (item.status === "not-separate") {
          var cap = document.createElement("span");
          cap.className = "lr-equation-caption";
          cap.textContent = label + " · formal proof takes another route";
          eqBar.appendChild(cap);
        } else if (item.status === "excluded" || item.status === "not-formalized") {
          var capEx = document.createElement("span");
          capEx.className = "lr-equation-caption";
          capEx.textContent = label + " · " + sm.buttonLabel.toLowerCase();
          eqBar.appendChild(capEx);
        }

        var eqBtn = document.createElement("button");
        eqBtn.type = "button";
        eqBtn.className = "lr-trigger " + sm.triggerClass;
        eqBtn.setAttribute("aria-expanded", "false");
        eqBtn.setAttribute("aria-controls", "lean-inspector");
        eqBtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        eqBtn.innerHTML = sm.icon + "<span>" + esc(sm.buttonLabel) + "</span>";
        eqBtn.addEventListener("click", function () {
          openItem(id, { opener: eqBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        eqBar.appendChild(eqBtn);
        registerTrigger(id, eqBtn);

        scrollParent.insertAdjacentElement("afterend", eqBar);
        state.domById[id] = target.tagName === "TR" ? target : scrollParent;
        return;
      }

      // Case C: Individual part inside an enumerated statement (li.ltx_item)
      // Place badge at the end of the part (never in the middle before a displayed equation).
      if (target.tagName === "LI" && target.classList.contains("ltx_item")) {
        var partBtn = document.createElement("button");
        partBtn.type = "button";
        partBtn.className = "lr-part-trigger" + (sm.partClass ? " " + sm.partClass : "");
        partBtn.setAttribute("aria-expanded", "false");
        partBtn.setAttribute("aria-controls", "lean-inspector");
        partBtn.setAttribute("aria-label", sm.pillLabel + " — " + label);
        var partText = (item.status === "verified" || item.status === "covered")
          ? (item.part ? (item.status === "covered" ? sm.buttonLabel : "Lean (" + item.part + ")") : sm.buttonLabel)
          : (item.part ? "(" + item.part + ") " + sm.buttonLabel : sm.buttonLabel);
        partBtn.innerHTML = sm.icon + "<span>" + esc(partText) + "</span>";
        partBtn.addEventListener("click", function () {
          openItem(id, { opener: partBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        registerTrigger(id, partBtn);

        var directParas = [];
        for (var ci = 0; ci < target.children.length; ci++) {
          if (target.children[ci].classList && target.children[ci].classList.contains("ltx_para")) {
            directParas.push(target.children[ci]);
          }
        }
        var lastContainer = directParas.length ? directParas[directParas.length - 1] : target;
        var lastChild = lastContainer.lastElementChild;
        if (lastChild && lastChild.tagName === "P" && lastChild.classList.contains("ltx_p")) {
          lastChild.appendChild(partBtn);
        } else {
          var endBar = document.createElement("div");
          endBar.className = "lr-part-end";
          endBar.appendChild(partBtn);
          lastContainer.appendChild(endBar);
        }
        return;
      }

      // Case D: Theorem-like environment (div.ltx_theorem)
      if (target.classList.contains("ltx_theorem")) {
        var heading = null;
        for (var hi = 0; hi < target.children.length; hi++) {
          if (target.children[hi].classList && target.children[hi].classList.contains("ltx_title_theorem")) {
            heading = target.children[hi];
            break;
          }
        }
        if (!heading) heading = target.querySelector(".ltx_title_theorem");
        var thmWrap = document.createElement("span");
        thmWrap.className = "lr-trigger-wrap";

        var thmBtn = document.createElement("button");
        thmBtn.type = "button";
        thmBtn.className = "lr-trigger " + sm.triggerClass;
        thmBtn.setAttribute("aria-expanded", "false");
        thmBtn.setAttribute("aria-controls", "lean-inspector");
        thmBtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        thmBtn.innerHTML = sm.icon + "<span>" + esc(sm.buttonLabel) + "</span>";
        thmBtn.addEventListener("click", function () {
          openItem(id, { opener: thmBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        thmWrap.appendChild(thmBtn);
        registerTrigger(id, thmBtn);

        if (heading) heading.appendChild(thmWrap);
        else target.insertAdjacentElement("afterbegin", thmWrap);
        return;
      }

      // Case F: Numbered figure, table, or caption (figure.ltx_figure, figure.ltx_table, figcaption)
      if (target.tagName === "FIGURE" || (target.tagName === "FIGCAPTION" && ((itemEditionInfo(item, state.edition) || {}).label || item.kind === "figure" || item.kind === "table"))) {
        var figCap = target.tagName === "FIGCAPTION" ? target : target.querySelector("figcaption");
        var figWrap = document.createElement("span");
        figWrap.className = "lr-trigger-wrap";
        var figBtn = document.createElement("button");
        figBtn.type = "button";
        figBtn.className = "lr-trigger " + sm.triggerClass;
        figBtn.setAttribute("aria-expanded", "false");
        figBtn.setAttribute("aria-controls", "lean-inspector");
        figBtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        figBtn.innerHTML = sm.icon + "<span>" + esc(sm.buttonLabel) + "</span>";
        figBtn.addEventListener("click", function () {
          openItem(id, { opener: figBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        figWrap.appendChild(figBtn);
        registerTrigger(id, figBtn);
        if (figCap) figCap.appendChild(figWrap);
        else target.appendChild(figWrap);
        return;
      }

      // Case G: Top-level paper container (e.g. abstract anchored to main#paper)
      if (target.tagName === "MAIN") {
        var absEl = target.querySelector(".ltx_abstract") || target.querySelector("h1, .ltx_title_document");
        var absTarget = absEl || target;
        state.domById[id] = absTarget;
        var absBtn = document.createElement("button");
        absBtn.type = "button";
        absBtn.className = "lr-prose-trigger";
        absBtn.setAttribute("aria-expanded", "false");
        absBtn.setAttribute("aria-controls", "lean-inspector");
        absBtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        absBtn.setAttribute("title", label);
        absBtn.textContent = "Lean · " + item.id;
        absBtn.addEventListener("click", function () {
          openItem(id, { opener: absBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        registerTrigger(id, absBtn);
        var absP = absEl && absEl.querySelector(".ltx_p");
        if (absP) absP.appendChild(absBtn);
        else if (absEl) absEl.appendChild(absBtn);
        return;
      }

      // Case G: Section heading anchor (section.ltx_section / ltx_subsection / ltx_appendix)
      if (target.tagName === "SECTION") {
        var secHeading = null;
        for (var si = 0; si < target.children.length; si++) {
          if (/^H[1-6]$/.test(target.children[si].tagName)) {
            secHeading = target.children[si];
            break;
          }
        }
        state.domById[id] = secHeading || target;
        if (item.status === "excluded" && item.kind === "section") {
          return;
        }
        var secWrap = document.createElement("span");
        secWrap.className = "lr-trigger-wrap";
        var secBtn = document.createElement("button");
        secBtn.type = "button";
        secBtn.className = "lr-trigger " + sm.triggerClass;
        secBtn.setAttribute("aria-expanded", "false");
        secBtn.setAttribute("aria-controls", "lean-inspector");
        secBtn.setAttribute("aria-label", sm.buttonLabel + " — " + label);
        secBtn.innerHTML = sm.icon + "<span>" + esc(sm.buttonLabel) + "</span>";
        secBtn.addEventListener("click", function () {
          openItem(id, { opener: secBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
        });
        secWrap.appendChild(secBtn);
        registerTrigger(id, secBtn);
        if (secHeading) secHeading.appendChild(secWrap);
        else target.insertAdjacentElement("afterbegin", secWrap);
        return;
      }

      // Case E: Paragraph / figure-caption / unnumbered prose claim anchor
      var proseBtn = document.createElement("button");
      proseBtn.type = "button";
      proseBtn.className = "lr-prose-trigger";
      proseBtn.setAttribute("aria-expanded", "false");
      proseBtn.setAttribute("aria-controls", "lean-inspector");
      var secNote = editionSectionText(item, state.edition);
      var ariaLbl = sm.buttonLabel + " — " + label + (secNote ? " (" + secNote + ")" : "");
      proseBtn.setAttribute("aria-label", ariaLbl);
      proseBtn.setAttribute("title", label + (secNote ? " · " + secNote : ""));
      proseBtn.textContent = "Lean · " + item.id;
      proseBtn.addEventListener("click", function () {
        openItem(id, { opener: proseBtn, scrollToPaper: false, resetTrail: true, pushHistory: true });
      });
      registerTrigger(id, proseBtn);
      if (target.tagName === "P" || target.tagName === "FIGCAPTION") {
        target.appendChild(proseBtn);
      } else {
        var ps = target.querySelectorAll(".ltx_p");
        var lastP = ps.length ? ps[ps.length - 1] : null;
        if (lastP) lastP.appendChild(proseBtn);
        else target.appendChild(proseBtn);
      }
    });
  }

  function isMobileSheet() {
    if (window.matchMedia) return window.matchMedia("(max-width: 819px)").matches;
    return window.innerWidth <= 819;
  }

  function syncModalState() {
    if (!state.panelEl) return;
    var modal = state.viewMode !== "closed" && isMobileSheet();
    state.panelEl.setAttribute("aria-modal", modal ? "true" : "false");
    var children = document.body.children;
    for (var i = 0; i < children.length; i++) {
      var child = children[i];
      if (child === state.panelEl || child === state.scrimEl || child === state.liveEl) continue;
      if (child.tagName === "SCRIPT" || child.tagName === "STYLE" || child.tagName === "NOSCRIPT") continue;
      if (modal) {
        if (child.getAttribute("data-lr-inert") !== "1") {
          child.setAttribute("data-lr-inert", "1");
          child.setAttribute("aria-hidden", "true");
          try { child.inert = true; } catch (e) {}
        }
      } else if (child.getAttribute("data-lr-inert") === "1") {
        child.removeAttribute("data-lr-inert");
        child.removeAttribute("aria-hidden");
        try { child.inert = false; } catch (e) {}
      }
    }
  }

  function getFocusableInPanel() {
    if (!state.panelEl) return [];
    var selector = 'a[href], button:not([disabled]), input:not([disabled]), select:not([disabled]), textarea:not([disabled]), summary, [tabindex]:not([tabindex="-1"])';
    var nodes = state.panelEl.querySelectorAll(selector);
    var out = [];
    for (var i = 0; i < nodes.length; i++) {
      var el = nodes[i];
      if (el.getClientRects().length === 0) continue;
      var closedDetails = el.closest("details:not([open])");
      if (closedDetails && el.tagName !== "SUMMARY" && !el.closest("summary")) continue;
      out.push(el);
    }
    return out;
  }

  function ensureFocusInPanelOnMobile() {
    if (state.viewMode === "closed" || !state.panelEl || !isMobileSheet()) return;
    if (!state.panelEl.contains(document.activeElement)) {
      state.panelEl.focus({ preventScroll: true });
    }
  }

  function captureOpener(explicitOpener) {
    if (explicitOpener && (!state.panelEl || !state.panelEl.contains(explicitOpener))) {
      state.openerEl = explicitOpener;
      return;
    }
    if (state.viewMode === "closed" && !state.openerEl) {
      var active = document.activeElement;
      if (active && active !== document.body && active !== document.documentElement &&
          (!state.panelEl || !state.panelEl.contains(active))) {
        state.openerEl = active;
      }
    }
  }

  function createPanelShell() {
    var scrim = document.createElement("div");
    scrim.className = "lr-scrim";
    scrim.setAttribute("aria-hidden", "true");
    scrim.addEventListener("click", function () { closePanel({ pushHistory: true }); });

    var panel = document.createElement("aside");
    panel.id = "lean-inspector";
    panel.className = "lr-panel";
    panel.setAttribute("role", "dialog");
    panel.setAttribute("aria-modal", "false");
    panel.setAttribute("aria-label", "Lean verification inspector");
    panel.setAttribute("tabindex", "-1");

    var head = document.createElement("div");
    head.className = "lr-panel-head";

    var body = document.createElement("div");
    body.className = "lr-panel-body";

    panel.appendChild(head);
    panel.appendChild(body);

    var live = document.createElement("div");
    live.className = "lr-live";
    live.setAttribute("role", "status");
    live.setAttribute("aria-live", "polite");

    document.body.appendChild(scrim);
    document.body.appendChild(panel);
    document.body.appendChild(live);

    state.scrimEl = scrim;
    state.panelEl = panel;
    state.panelHeadEl = head;
    state.panelBodyEl = body;
    state.liveEl = live;

    document.addEventListener("keydown", function (ev) {
      if (state.viewMode === "closed") return;
      if (ev.key === "Escape") {
        ev.preventDefault();
        closePanel({ pushHistory: true });
        return;
      }
      if (ev.key === "Tab" && isMobileSheet()) {
        var focusables = getFocusableInPanel();
        if (!focusables.length) {
          ev.preventDefault();
          state.panelEl.focus({ preventScroll: true });
          return;
        }
        var first = focusables[0];
        var last = focusables[focusables.length - 1];
        var active = document.activeElement;
        if (ev.shiftKey) {
          if (active === first || active === state.panelEl || !state.panelEl.contains(active)) {
            ev.preventDefault();
            last.focus();
          }
        } else {
          if (active === last || active === state.panelEl || !state.panelEl.contains(active)) {
            ev.preventDefault();
            first.focus();
          }
        }
      }
    });

    window.addEventListener("resize", syncModalState);
  }

  function setExpandedTrigger(activeId) {
    Object.keys(state.triggersById).forEach(function (id) {
      state.triggersById[id].forEach(function (btn) {
        btn.setAttribute("aria-expanded", id === activeId ? "true" : "false");
      });
    });
  }

  function highlightPaperElement(record, shouldScroll, instant) {
    if (state.inspectedEl) {
      state.inspectedEl.classList.remove(
        "lr-inspected",
        "lr-inspected--definition",
        "lr-inspected--assumption",
        "lr-inspected--alternate",
        "lr-inspected--neutral",
        "lr-flash"
      );
      state.inspectedEl = null;
    }
    if (!record) return;
    var el = state.domById[record.id];
    if (!el && record.parent) el = state.domById[record.parent];
    if (!el && record.covered_by) el = state.domById[record.covered_by];
    if (!el) {
      var anchor = itemReadingAnchor(record);
      if (anchor) el = document.getElementById(anchor);
    }
    if (!el) return;

    var sm = record.kind ? statusMeta(record) : null;
    el.classList.add("lr-inspected");
    if (sm && sm.inspectClass && sm.inspectClass !== "lr-inspected") {
      el.classList.add(sm.inspectClass);
    }
    state.inspectedEl = el;

    if (shouldScroll) {
      var rect = el.getBoundingClientRect();
      var far = Math.abs(rect.top) > window.innerHeight * 1.5;
      try {
        el.scrollIntoView({ behavior: (instant || far) ? "instant" : "smooth", block: "center" });
      } catch (e) {
        el.scrollIntoView(true);
      }
      el.classList.remove("lr-flash");
      void el.offsetWidth;
      el.classList.add("lr-flash");
    }
  }

  function canonicalUrlFor(hash) {
    var base = window.location.href.split("#")[0];
    return hash ? base + "#" + hash : base;
  }

  function updateHash(hash, push) {
    state.suppressHash = true;
    var target = hash ? "#" + hash : window.location.pathname + window.location.search;
    var snapshot = {
      lrHash: hash || "",
      lrStack: state.navStack.map(function (s) { return Object.assign({}, s); }),
      lrOrigin: state.origin ? Object.assign({}, state.origin) : null
    };
    try {
      if (push) window.history.pushState(snapshot, "", target);
      else window.history.replaceState(snapshot, "", target);
    } catch (e) {
      if (hash) window.location.hash = hash;
    }
    window.setTimeout(function () { state.suppressHash = false; }, 0);
  }

  function copyText(text, label) {
    function done() { announce(label + " copied."); }
    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function" && window.isSecureContext) {
      navigator.clipboard.writeText(text).then(done).catch(fallbackCopy);
    } else {
      fallbackCopy();
    }
    function fallbackCopy() {
      var ta = document.createElement("textarea");
      ta.value = text;
      ta.setAttribute("readonly", "");
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand("copy"); } catch (e) {}
      document.body.removeChild(ta);
      done();
    }
  }

  function renderReturnBar() {
    if (!state.navStack.length) return "";
    var prev = state.navStack[state.navStack.length - 1];
    var showOrigin = state.origin && state.navStack.length >= 2 &&
      (!prev || prev.id !== state.origin.id);
    var trailLabels = state.navStack.map(function (s) { return s.label; });
    var curLabel = state.viewMode === "item" && state.activeId
      ? itemLabel(state.itemsById[state.activeId])
      : state.viewMode === "passage" && state.activePassage
        ? passageLabel(state.passagesById[state.activePassage])
        : (state.viewMode === "decl" && state.activeDecl ? state.activeDecl.split(".").pop() : "Index");
    trailLabels.push(curLabel);

    var html = '<div class="lr-return-bar">';
    html += '<button type="button" class="lr-return-btn" data-action="nav-back">← Back to ' + esc(prev.label) + "</button>";
    if (showOrigin) {
      html += '<button type="button" class="lr-return-btn lr-return-origin" data-action="nav-origin">↩ Return to ' + esc(state.origin.label) + "</button>";
    }
    if (trailLabels.length <= 5) {
      html += '<span class="lr-trail-text">' + esc(trailLabels.join(" → ")) + "</span>";
    }
    html += "</div>";
    return html;
  }

  function renderPartTabs(item) {
    var parent = item.parent ? state.itemsById[item.parent] : item;
    if (!parent || !parent.parts || !parent.parts.length) return "";
    var tabs = '<div class="lr-parts" role="tablist" aria-label="Statement parts">';
    tabs +=
      '<button type="button" role="tab" class="lr-tab" aria-selected="' +
      (item.id === parent.id ? "true" : "false") +
      '" data-switch-part="' + esc(parent.id) + '">All parts</button>';
    parent.parts.forEach(function (pid) {
      var pe = state.itemsById[pid];
      if (!pe) return;
      var lbl = pe.part ? "Part (" + pe.part + ")" : itemLabel(pe);
      tabs +=
        '<button type="button" role="tab" class="lr-tab" aria-selected="' +
        (item.id === pid ? "true" : "false") +
        '" data-switch-part="' + esc(pid) + '">' + esc(lbl) + "</button>";
    });
    tabs += "</div>";
    return tabs;
  }

  function renderEditions(record, recordKind) {
    if (!record || !record.editions) return "";
    var order = availableEditions();
    var noun = recordKind === "passage" ? "passage" : "item";
    var html = '<div class="lr-editions"><span class="lr-editions-label">Editions containing this ' + noun + "</span>";
    order.forEach(function (edKey) {
      var edName = editionName(edKey);
      var info = record.editions[edKey];
      if (!info) {
        html += '<span class="lr-edition-pill lr-edition-pill--absent">' + esc(edName) + ": not included</span>";
        return;
      }
      var pdfHref = state.pdfs[edKey] || null;
      var place = editionPlaceText(info);
      var secTitle = (!info.label && info.section && info.section.title) ? info.section.title : "";
      var placeHtml = place
        ? '<strong' + (secTitle ? ' title="' + esc(place + ": " + secTitle) + '"' : "") + ">" + esc(place) + "</strong>"
        : "<strong>included</strong>";
      var pieces = [esc(edName) + ": " + placeHtml];
      if (info.page) {
        if (pdfHref) {
          pieces.push('<a href="' + esc(pdfHref + "#page=" + info.page) + '" target="_blank" rel="noopener">PDF p.&nbsp;' + esc(info.page) + "</a>");
        } else {
          pieces.push("p.&nbsp;" + esc(info.page));
        }
      }
      if (edKey === state.edition && (info.anchor || info.container)) {
        pieces.push('<button type="button" class="lr-tok-ref" data-action="locate-paper">this passage</button>');
      }
      html += '<span class="lr-edition-pill">' + pieces.join(" · ") + "</span>";
    });
    html += "</div>";
    return html;
  }

  function renderDeclarationCard(binding, index, traceFragments, expandByDefault) {
    var meta = (state.corr.declarations && state.corr.declarations[binding.name]) || null;
    var textRec = (state.declTexts && state.declTexts[binding.name]) || null;
    var vocabRole = (state.corr.vocabulary && state.corr.vocabulary.role) || {};
    var vocabRel = (state.corr.vocabulary && state.corr.vocabulary.relation) || {};

    var isPrimary = binding.role === "statement" || binding.role === "definition";
    var roleClass = binding.role === "definition" ? "lr-role-tag--definition"
      : (binding.role === "example" || binding.role === "counterexample") ? "lr-role-tag--example"
      : (binding.role === "component" || binding.role === "assumption" || binding.role === "hypothesis") ? "lr-role-tag--component"
      : binding.role === "support" ? "lr-role-tag--support" : "";
    var relClass = (binding.relation === "special-case" || binding.relation === "weaker") ? "lr-role-tag--special" : "";
    var viewPref = state.declViewPref[binding.name] || "source";
    var roleLabel = {
      statement: "Principal statement",
      definition: "Definition",
      assumption: "Assumption",
      hypothesis: "Hypothesis",
      example: "Example",
      counterexample: "Counterexample",
      component: "Component",
      support: "Support"
    }[binding.role] || binding.role;
    var showExpanded = (expandByDefault !== undefined ? Boolean(expandByDefault) : (isPrimary || index === 0)) ||
      Boolean(traceFragments && traceFragments.length);

    var html = '<article class="lr-decl-card' + (isPrimary && expandByDefault !== false ? " lr-decl-card--primary" : "") + '">';
    html += '<div class="lr-decl-head">';
    html += '<code class="lr-decl-name">' + esc(binding.name) + "</code>";
    html += '<div class="lr-decl-tags">';
    if (binding.role) {
      html += '<span class="lr-role-tag ' + roleClass + '" title="' + esc(vocabRole[binding.role] || "") + '">' + esc(roleLabel) + "</span>";
    }
    if (binding.clause) {
      html += '<span class="lr-role-tag lr-role-tag--clause">' + esc(binding.clause) + "</span>";
    }
    if (binding.relation) {
      html += '<span class="lr-role-tag ' + relClass + '" title="' + esc(vocabRel[binding.relation] || "") + '">' + esc(binding.relation) + "</span>";
    }
    html += "</div></div>";

    if (binding.note) {
      html += '<p class="lr-decl-note">' + formatProse(binding.note) + "</p>";
    }

    var locParts = [];
    if (meta && meta.path && meta.line) {
      locParts.push(esc(meta.path) + ":" + esc(meta.line) + (meta.last_line && meta.last_line > meta.line ? "–" + esc(meta.last_line) : ""));
    }
    if (meta && meta.kind) locParts.push(esc(meta.kind));
    if (meta && meta.axioms) {
      var approved = new Set((state.corr.lean && state.corr.lean.approved_axioms) || ["propext", "Classical.choice", "Quot.sound"]);
      var extra = meta.axioms.filter(function (a) { return !approved.has(a); });
      locParts.push(extra.length ? "axioms: " + esc(meta.axioms.join(", ")) : "standard axioms");
    }
    if (locParts.length) {
      html += '<div class="lr-decl-meta"><span>' + locParts.join(" · ") + "</span></div>";
    }

    if (textRec && textRec.doc && showExpanded) {
      html += '<div class="lr-decl-doc">' + formatDoc(textRec.doc) + "</div>";
    }

    var hasSig = Boolean(textRec && textRec.signature);
    var hasType = Boolean(textRec && textRec.type);

    if (textRec && (hasSig || hasType)) {
      if (showExpanded) {
        var activeCode = (viewPref === "type" && hasType) ? textRec.type : (textRec.signature || textRec.type);
        var renderedCode = (traceFragments && traceFragments.length)
          ? highlightLeanWithTrace(activeCode, binding.name, traceFragments)
          : highlightLean(activeCode, binding.name);
        html +=
          '<div class="lr-code-toolbar">' +
          '<div class="lr-code-tabs">' +
          (hasSig ? '<button type="button" class="lr-code-toggle" data-decl-toggle="' + esc(binding.name) + '" data-mode="source" aria-pressed="' + (viewPref !== "type" ? "true" : "false") + '">Lean signature</button>' : "") +
          (hasType ? '<button type="button" class="lr-code-toggle" data-decl-toggle="' + esc(binding.name) + '" data-mode="type" aria-pressed="' + (viewPref === "type" ? "true" : "false") + '">Kernel type</button>' : "") +
          "</div>" +
          '<button type="button" class="lr-code-toggle" data-copy-decl="' + esc(binding.name) + '">Copy name</button>' +
          "</div>" +
          '<pre class="lr-code' + (viewPref === "type" ? " lr-code--wrap" : "") + '"><code>' + renderedCode + "</code></pre>";
      } else {
        html +=
          '<details class="lr-details" style="margin:8px 12px 10px;" data-lazy-sig="' + esc(binding.name) + '">' +
          "<summary>Show Lean signature</summary>" +
          '<div class="lr-lazy-slot" style="padding-top:4px;"></div></details>';
      }
    } else if (!state.declTexts) {
      html += '<div class="lr-decl-meta">Loading Lean signature…</div>';
    }

    // Optional lazy proof expansion when proofs.json is bundled and declaration has a separate proof
    if (hasSeparateProof(meta, textRec)) {
      var approxLines = Math.max(1, meta.last_line - meta.line);
      var lineLabel = approxLines === 1 ? "1 line" : "~" + approxLines + " lines";
      html +=
        '<details class="lr-details" style="margin:0 12px 10px;" data-lazy-proof="' + esc(binding.name) + '">' +
        "<summary>Expand Lean proof (" + lineLabel + ")</summary>" +
        '<div class="lr-lazy-slot"></div></details>';
    }

    html += "</article>";
    return html;
  }

  function hasTopLevelProofBody(sig) {
    if (!sig) return false;
    var OPEN = "([{\u2983\u27e8";
    var CLOSE = ")]}\u2984\u27e9";
    var depth = 0;
    var pending = 0;
    for (var i = 0; i < sig.length; i++) {
      var ch = sig.charAt(i);
      if (OPEN.indexOf(ch) !== -1) {
        depth++;
      } else if (CLOSE.indexOf(ch) !== -1) {
        if (depth > 0) depth--;
      } else if (depth === 0) {
        if (sig.slice(i, i + 2) === ":=") {
          if (pending === 0) return true;
          pending--;
          i++;
          continue;
        }
        var prev = i > 0 ? sig.charAt(i - 1) : " ";
        if (!/[\w.']/.test(prev)) {
          var rest = sig.slice(i);
          if (/^(?:letI?|haveI?)(?![\w'])/.test(rest)) {
            pending++;
          } else if (/^where(?![\w'])/.test(rest)) {
            return true;
          }
        }
        if ((i === 0 || sig.charAt(i - 1) === "\n") && /^[ \t]*\|[ \t]+[^\n]*?=>/.test(sig.slice(i))) {
          return true;
        }
      }
    }
    return false;
  }

  function hasSeparateProof(meta, textRec) {
    if (!state.hasProofs || !meta) return false;
    if (!(typeof meta.line === "number" && typeof meta.last_line === "number" && meta.last_line >= meta.line)) {
      return false;
    }
    if (meta.keyword === "theorem" || meta.keyword === "lemma") return true;
    if (meta.kind === "theorem" && meta.keyword !== "alias") {
      if (textRec && textRec.signature && hasTopLevelProofBody(textRec.signature)) {
        return false;
      }
      return true;
    }
    return false;
  }

  function isPrimaryBinding(binding) {
    return binding.role === "statement" || binding.role === "definition";
  }

  function asList(val) {
    if (Array.isArray(val)) return val.filter(function (x) { return x !== null && x !== undefined && x !== ""; });
    if (val !== null && val !== undefined && val !== "") return [val];
    return [];
  }

  function normalizeDeclEntry(entry, defaultRole) {
    if (!entry) return null;
    if (typeof entry === "string") {
      return { name: entry, role: defaultRole || "support", relation: "", clause: "", note: "", shows: [], clauses: [] };
    }
    var name = entry.name || entry.declaration || "";
    if (!name) return null;
    var role = entry.role || defaultRole || "statement";
    var isExample = role === "example" || role === "counterexample";
    var clauses = Array.isArray(entry.clauses)
      ? entry.clauses.filter(function (c) { return c && typeof c === "object"; })
      : [];
    return {
      name: name,
      role: role,
      relation: entry.relation || "",
      clause: entry.clause || "",
      note: isExample
        ? (entry.shows || entry.gives || entry.note || "")
        : (entry.gives || entry.note || ""),
      shows: isExample ? [] : asList(entry.shows),
      clauses: clauses
    };
  }

  function claimCoversPart(claim, partToken) {
    if (!claim || !partToken) return false;
    if (asList(claim.covers).indexOf(partToken) !== -1) return true;
    var inPrincipal = asList(claim.principal).some(function (p) {
      if (!p || typeof p !== "object" || !Array.isArray(p.clauses)) return false;
      return p.clauses.some(function (cl) {
        return cl && asList(cl.covers).indexOf(partToken) !== -1;
      });
    });
    if (inPrincipal) return true;
    return asList(claim.hypotheses).some(function (h) {
      return h && typeof h === "object" && asList(h.covers).indexOf(partToken) !== -1;
    });
  }

  function resolveItemClaims(item) {
    if (!item) return { claims: [], sourceItem: null, fromParent: false, activePart: null };
    var parent = (item.parent || item.covered_by) ? state.itemsById[item.parent || item.covered_by] : null;
    var activePart = item.part || null;
    if (Array.isArray(item.claims) && item.claims.length) {
      if (typeof item.claims[0] === "object" && item.claims[0] !== null) {
        return { claims: item.claims, sourceItem: item, fromParent: false, activePart: activePart };
      }
      if (parent && Array.isArray(parent.claims) && parent.claims.length) {
        var byClaimId = {};
        parent.claims.forEach(function (c) { if (c && c.id) byClaimId[c.id] = c; });
        var matched = [];
        item.claims.forEach(function (cid) {
          if (byClaimId[cid]) matched.push(byClaimId[cid]);
        });
        if (matched.length) return { claims: matched, sourceItem: parent, fromParent: true, activePart: activePart };
      }
    }
    if (activePart && parent && Array.isArray(parent.claims) && parent.claims.length) {
      var byCover = parent.claims.filter(function (c) { return claimCoversPart(c, activePart); });
      if (byCover.length) return { claims: byCover, sourceItem: parent, fromParent: true, activePart: activePart };
    }
    return { claims: [], sourceItem: item, fromParent: false, activePart: activePart };
  }

  function claimKindMeta(kind) {
    var k = String(kind || "result").toLowerCase();
    if (k === "result") return { label: "Formalized result", pillClass: "", cardClass: "lr-claim--result" };
    if (k === "definition") return { label: "Definition", pillClass: "lr-status-pill--definition", cardClass: "lr-claim--definition" };
    if (k === "assumption") return { label: "Assumption", pillClass: "lr-status-pill--assumption", cardClass: "lr-claim--assumption" };
    if (k === "overview") return { label: "Section overview", pillClass: "lr-status-pill--assumption", cardClass: "lr-claim--overview" };
    if (k === "observation") return { label: "Numerical observation", pillClass: "lr-status-pill--alternate", cardClass: "lr-claim--observation" };
    if (k === "open") return { label: "Open question", pillClass: "lr-status-pill--neutral", cardClass: "lr-claim--open" };
    if (k === "commentary") return { label: "Exposition / commentary", pillClass: "lr-status-pill--neutral", cardClass: "lr-claim--commentary" };
    return { label: kind || "Claim", pillClass: "lr-status-pill--neutral", cardClass: "" };
  }

  function renderCollapsedDeclGroup(groupKey, title, bindings, opts) {
    opts = opts || {};
    if (!bindings || !bindings.length) return "";
    var traceDecl = opts.traceDecl || null;
    var traceFrags = opts.traceFrags || null;
    var hasTraceTarget = Boolean(traceDecl && bindings.some(function (b) { return b.name === traceDecl; }));
    var isOpen = Boolean(state.openGroups[groupKey] || hasTraceTarget);
    var limit = state.groupLimits[groupKey] || 10;
    var shown = bindings.slice(0, limit);
    if (hasTraceTarget && !shown.some(function (b) { return b.name === traceDecl; })) {
      var tb = bindings.find(function (b) { return b.name === traceDecl; });
      if (tb) shown = shown.concat([tb]);
    }
    var extraClass = opts.extraClass ? " " + opts.extraClass : "";
    var groupKind = opts.groupKind || groupKey.split(":").pop();
    var html = '<details class="lr-details lr-group' + extraClass + '" data-group-key="' + esc(groupKey) + '" data-decl-group="' + esc(groupKind) + '"' + (isOpen ? " open" : "") + ">";
    html += "<summary>" + esc(title) + " (" + bindings.length + ")</summary>";
    html += '<div class="lr-details-body">';
    if (opts.note) {
      html += '<p class="lr-group-note">' + esc(opts.note) + "</p>";
    }
    shown.forEach(function (binding) {
      var isTraceHit = Boolean(traceDecl && binding.name === traceDecl);
      html += renderDeclarationCard(binding, -1, isTraceHit ? traceFrags : null, isTraceHit);
    });
    if (bindings.length > limit) {
      html += '<button type="button" class="lr-more-btn" data-more-group="' + esc(groupKey) + '">Show more (' + (bindings.length - limit) + " remaining)</button>";
    }
    html += "</div></details>";
    return html;
  }

  function renderClaimBlock(claim, claimIdx, item, singleClaim, activePart, traceState) {
    traceState = traceState || {};
    var km = claimKindMeta(claim.kind);
    var kindKey = String(claim.kind || "result").toLowerCase();
    var defaultRole = kindKey === "definition" ? "definition" : (kindKey === "assumption" ? "assumption" : "statement");
    var principals = asList(claim.principal).map(function (p) {
      var entry = normalizeDeclEntry(p, defaultRole);
      if (entry && !(p && typeof p === "object" && p.role) && kindKey === "result") {
        var dm = state.corr.declarations && state.corr.declarations[entry.name];
        if (dm && dm.kind === "definition") entry.role = "definition";
      }
      return entry;
    }).filter(Boolean);
    var overviewRecords = asList(claim.records);
    var claimDefs = asList(claim.definitions).map(function (d) { return normalizeDeclEntry(d, "definition"); }).filter(Boolean);
    var claimExamples = asList(claim.examples).map(function (e) { return normalizeDeclEntry(e, "example"); }).filter(Boolean);
    var hyps = asList(claim.hypotheses);
    var diffs = asList(claim.differences);
    var coversSet = [];
    asList(claim.covers).forEach(function (c) { if (coversSet.indexOf(c) === -1) coversSet.push(c); });
    principals.forEach(function (p) {
      (p.clauses || []).forEach(function (cl) {
        asList(cl.covers).forEach(function (c) { if (coversSet.indexOf(c) === -1) coversSet.push(c); });
      });
    });
    hyps.forEach(function (h) {
      if (h && typeof h === "object") {
        asList(h.covers).forEach(function (c) { if (coversSet.indexOf(c) === -1) coversSet.push(c); });
      }
    });
    var vocabRel = (state.corr.vocabulary && state.corr.vocabulary.relation) || {};

    var html = '<section class="lr-section lr-claim ' + km.cardClass + '" data-claim-id="' + esc(claim.id || String(claimIdx)) + '" data-claim-kind="' + esc(kindKey) + '">';
    html += '<div class="lr-claim-head">';
    var headingText = claim.title || (coversSet.length ? "Part (" + coversSet.join(", ") + ")" : (singleClaim ? "Formalized claim" : "Claim " + (claimIdx + 1)));
    html += '<h3 class="lr-claim-title">' + formatPreview(headingText) + "</h3>";
    html += '<div class="lr-claim-badges">';
    html += '<span class="lr-status-pill ' + km.pillClass + '" style="font-size:11px;padding:1px 8px;">' + esc(km.label) + "</span>";
    if (claim.relation && claim.relation !== "none") {
      var relCls = (claim.relation === "special-case" || claim.relation === "weaker") ? "lr-role-tag--special" : "";
      html += '<span class="lr-role-tag ' + relCls + '" title="' + esc(vocabRel[claim.relation] || "") + '">' + esc(claim.relation) + "</span>";
    }
    if (!singleClaim && coversSet.length) {
      html += '<span class="lr-role-tag lr-role-tag--neutral">Covers ' + esc(coversSet.map(function (c) { return "(" + c + ")"; }).join(", ")) + "</span>";
    }
    html += "</div></div>";

    if (claim.printed) {
      html += '<p class="lr-claim-printed" data-claim-printed>' + formatProse(claim.printed) + "</p>";
    }

    if (!principals.length && (kindKey === "overview" || kindKey === "observation" || kindKey === "open" || kindKey === "commentary")) {
      var nonProofMsg = kindKey === "overview"
        ? "Section overview — every assertion in this section is verified under the individual records listed below."
        : kindKey === "observation"
          ? "Numerical or simulated observation — checked outside the Lean theorem prover, not claimed as a formal proof."
          : kindKey === "open"
            ? "Open question — outside the Lean formalization; no formal proof is claimed."
            : "Expository commentary — summarizes or interprets the surrounding formal results without a separate proof obligation.";
      var calloutCls = kindKey === "overview"
        ? "lr-callout--assumption"
        : (kindKey === "observation" ? "" : "lr-callout--neutral");
      html += '<div class="lr-callout ' + calloutCls + '"><strong>' + esc(km.label) + "</strong><p>" + esc(nonProofMsg) + "</p>" +
        (claim.evidence ? "<p><strong>Check run:</strong> " + formatProse(claim.evidence) + "</p>" : "") +
        "</div>";
    }

    if (overviewRecords.length) {
      html += '<div class="lr-claim-records" data-claim-records>';
      html += '<div class="lr-guide-sub">Records in this section (' + overviewRecords.length + ")</div>";
      html += '<ul class="lr-index-list">';
      overviewRecords.forEach(function (rid) {
        var rec = state.itemsById[rid];
        if (!rec) {
          html += '<li><span class="lr-index-item"><code>' + esc(rid) + "</code></span></li>";
          return;
        }
        var rsm = statusMeta(rec);
        var recClaims = resolveItemClaims(rec).claims;
        var preview = (recClaims.length && (recClaims[0].printed || recClaims[0].title)) ||
          (rec.explanation && rec.explanation.reads) || rec.statement || "";
        html +=
          '<li><button type="button" class="lr-index-item" data-follow-item="' + esc(rid) + '">' +
          '<span class="lr-index-item-top"><span class="lr-index-item-label">' + formatPreview(itemLabel(rec)) + "</span>" +
          '<span class="lr-status-pill ' + rsm.pillClass + '" style="font-size:11px;padding:1px 8px;">' + esc(rsm.buttonLabel) + "</span></span>" +
          (preview ? '<span class="lr-index-item-words">' + formatPreview(preview) + "</span>" : "") +
          '<span class="lr-index-item-meta"><code>' + esc(rid) + "</code></span>" +
          "</button></li>";
      });
      html += "</ul></div>";
    }

    var activeHl = state.activeClaimHighlight && state.activeClaimHighlight.claimIdx === claimIdx ? state.activeClaimHighlight : null;
    var isAssumptionDefs = kindKey === "assumption" && !principals.length && claimDefs.length > 0;
    var visiblePrincipals = isAssumptionDefs ? claimDefs : principals;
    var collapsedClaimDefs = isAssumptionDefs ? [] : claimDefs;

    if (visiblePrincipals.length) {
      var headingWord = kindKey === "definition"
        ? (visiblePrincipals.length === 1 ? "Principal Lean definition" : "Principal Lean definitions (" + visiblePrincipals.length + ")")
        : isAssumptionDefs
          ? (visiblePrincipals.length === 1 ? "Lean assumption definition" : "Lean assumption definitions (" + visiblePrincipals.length + ")")
          : kindKey === "assumption"
            ? (visiblePrincipals.length === 1 ? "Principal Lean assumption" : "Principal Lean assumptions (" + visiblePrincipals.length + ")")
            : (visiblePrincipals.length === 1 ? "Principal Lean statement" : "Principal Lean statements (" + visiblePrincipals.length + ")");
      html += '<div class="lr-claim-principal" data-claim-principal>';
      html += '<div class="lr-guide-sub">' + esc(headingWord) + "</div>";
      var matchedHypFrags = [];
      if (activePart) {
        hyps.forEach(function (h) {
          if (h && typeof h === "object" && asList(h.covers).indexOf(activePart) !== -1) {
            asList(h.lean).forEach(function (f) { matchedHypFrags.push(f); });
          }
        });
      }

      function renderClauseRowHtml(cl, pIdx, clIdx, bindingName, isPartMatched) {
        var cLean = asList(cl.lean);
        var cCovers = asList(cl.covers);
        var cPressed = Boolean(
          activeHl && activeHl.kind === "clause" && activeHl.pIdx === pIdx && activeHl.clauseIdx === clIdx
        );
        var cInteractive = cLean.length > 0;
        var rowCls = "lr-hyp-row lr-hyp-row--conclusion" +
          (cInteractive ? " lr-hyp-row--interactive" : "") +
          (isPartMatched ? " lr-clause-row--matched" : "");
        var out = '<div ' + (cInteractive ? 'role="button" tabindex="0" ' : "") +
          'class="' + rowCls + '"' +
          (cInteractive ? ' data-clause-claim="' + claimIdx + '" data-clause-pidx="' + pIdx + '" data-clause-idx="' + clIdx + '" data-clause-decl="' + esc(bindingName) + '" aria-pressed="' + (cPressed ? "true" : "false") + '"' : "") +
          (isPartMatched ? ' data-part-matched-clause="1"' : "") + ">";
        out += '<div class="lr-hyp-paper"><span class="lr-step-pill">' +
          esc(cCovers.length ? "Clause (" + cCovers.join(", ") + ")" : "Conclusion") +
          "</span> " + formatProse(cl.paper || "") + "</div>";
        if (cLean.length) {
          out += '<code class="lr-trace-lean lr-hyp-lean">' + highlightLean(cLean.join("\n"), null) + "</code>";
        }
        if (cl.note) {
          out += '<p class="lr-hyp-note">' + formatProse(cl.note) + "</p>";
        }
        out += "</div>";
        return out;
      }

      visiblePrincipals.forEach(function (binding, pIdx) {
        var clauses = binding.clauses || [];
        var matchedClauses = [];
        var otherClauses = [];
        clauses.forEach(function (cl, clIdx) {
          var isMatch = Boolean(activePart && asList(cl.covers).indexOf(activePart) !== -1);
          if (isMatch) matchedClauses.push({ cl: cl, clIdx: clIdx, matched: true });
          else otherClauses.push({ cl: cl, clIdx: clIdx, matched: false });
        });
        var hasPartClauseSubset = Boolean(activePart && matchedClauses.length > 0 && otherClauses.length > 0);
        var defaultClauseFrags = [];
        (matchedClauses.length ? matchedClauses : otherClauses).forEach(function (entry) {
          asList(entry.cl.lean).forEach(function (f) { defaultClauseFrags.push(f); });
        });

        var isTraceTarget = Boolean(traceState.traceFrags && traceState.traceDecl === binding.name);
        var isInteractiveTarget = Boolean(activeHl && (!activeHl.declName || activeHl.declName === binding.name));
        var expandCard = singleClaim || visiblePrincipals.length <= 3 || pIdx < 2 || isInteractiveTarget || isTraceTarget || matchedClauses.length > 0 || matchedHypFrags.length > 0;
        var hlFrags = null;
        if (isInteractiveTarget) {
          hlFrags = activeHl.fragments;
        } else if (isTraceTarget) {
          hlFrags = traceState.traceFrags;
        } else if (expandCard && matchedClauses.length && defaultClauseFrags.length) {
          hlFrags = defaultClauseFrags;
        } else if (expandCard && matchedHypFrags.length) {
          hlFrags = matchedHypFrags;
        } else if (expandCard && defaultClauseFrags.length) {
          hlFrags = defaultClauseFrags;
        } else if (expandCard && binding.shows && binding.shows.length) {
          hlFrags = binding.shows;
        }

        html += renderDeclarationCard(binding, pIdx, hlFrags, expandCard);

        if (clauses.length) {
          html += '<div class="lr-claim-clauses" data-claim-conclusion>';
          var primaryList = hasPartClauseSubset ? matchedClauses : matchedClauses.concat(otherClauses);
          html += '<div class="lr-hyp-list">';
          primaryList.forEach(function (entry) {
            html += renderClauseRowHtml(entry.cl, pIdx, entry.clIdx, binding.name, entry.matched);
          });
          html += "</div>";
          if (hasPartClauseSubset) {
            var sibKey = "claim:" + (claim.id || claimIdx) + ":p" + pIdx + ":otherclauses";
            var sibOpen = Boolean(state.openGroups[sibKey] || (activeHl && activeHl.kind === "clause" && activeHl.pIdx === pIdx && otherClauses.some(function (e) { return e.clIdx === activeHl.clauseIdx; })));
            html += '<details class="lr-details lr-group" data-group-key="' + esc(sibKey) + '" data-decl-group="sibling-clauses"' + (sibOpen ? " open" : "") + ">";
            html += "<summary>Other clauses of this Lean theorem (" + otherClauses.length + ")</summary>";
            html += '<div class="lr-details-body"><div class="lr-hyp-list" style="margin:0;">';
            otherClauses.forEach(function (entry) {
              html += renderClauseRowHtml(entry.cl, pIdx, entry.clIdx, binding.name, false);
            });
            html += "</div></div></details>";
          }
          html += "</div>";
        }
      });
      html += "</div>";
    }

    if (claim.conclusion) {
      var concl = claim.conclusion;
      var cIsObj = concl && typeof concl === "object";
      var cPaper = cIsObj ? (concl.paper || "") : String(concl);
      var cLeanList = cIsObj ? asList(concl.lean) : [];
      var cNote = cIsObj ? (concl.note || "") : "";
      var cDecl = cIsObj ? (concl.declaration || concl.name || "") : "";
      var cPressed = Boolean(state.activeClaimHighlight && state.activeClaimHighlight.claimIdx === claimIdx && state.activeClaimHighlight.rowIdx === -1);
      var cInteractive = cLeanList.length > 0;
      html += '<div class="lr-claim-conclusion" data-claim-conclusion>';
      html += '<div class="lr-guide-sub">Formal conclusion' + (cInteractive ? " (select to highlight in Lean)" : "") + "</div>";
      html += '<div ' + (cInteractive ? 'role="button" tabindex="0" ' : "") +
        'class="lr-hyp-row lr-hyp-row--conclusion' + (cInteractive ? " lr-hyp-row--interactive" : "") + '"' +
        (cInteractive ? ' data-hyp-claim="' + claimIdx + '" data-hyp-idx="-1" data-hyp-decl="' + esc(cDecl) + '" aria-pressed="' + (cPressed ? "true" : "false") + '"' : "") + ">";
      if (cPaper) {
        html += '<div class="lr-hyp-paper"><span class="lr-step-pill">Conclusion</span> ' + formatProse(cPaper) + "</div>";
      }
      if (cLeanList.length) {
        html += '<code class="lr-trace-lean lr-hyp-lean">' + highlightLean(cLeanList.join("\n"), null) + "</code>";
      }
      if (cNote) {
        html += '<p class="lr-hyp-note">' + formatProse(cNote) + "</p>";
      }
      html += "</div></div>";
    }

    if (claim.argument || diffs.length) {
      html += '<div class="lr-guide-box">';
      if (claim.argument) {
        var argLabel = principals.length > 1
          ? "How these Lean conclusions imply the printed claim"
          : (kindKey === "definition" || kindKey === "assumption" ? "How the Lean form matches the paper" : "How the Lean conclusion implies the printed claim");
        html += '<div data-claim-argument>';
        html += '<div class="lr-guide-sub" style="margin-top:0;">' + esc(argLabel) + "</div>";
        html += "<p>" + formatProse(claim.argument) + "</p>";
        html += "</div>";
      }
      if (diffs.length) {
        html += '<div data-claim-diffs>';
        html += '<div class="lr-guide-sub">Generality &amp; scope notes</div>';
        html += '<ul class="lr-guide-list lr-diff-list">';
        diffs.forEach(function (d) { html += "<li>" + formatProse(d) + "</li>"; });
        html += "</ul></div>";
      }
      html += "</div>";
    }

    if (hyps.length) {
      html += '<div class="lr-claim-hyps" data-claim-hyps>';
      html += '<div class="lr-guide-sub">Hypotheses &amp; setting (' + hyps.length + " · select a row to highlight in Lean)</div>";
      html += '<div class="lr-hyp-list">';
      hyps.forEach(function (h, hIdx) {
        var isObj = h && typeof h === "object";
        var hPaper = isObj ? (h.paper || "") : String(h);
        var hLeanList = isObj ? asList(h.lean) : [];
        var hNote = isObj ? (h.note || "") : "";
        var hDecl = isObj ? (h.declaration || h.name || "") : "";
        var hCovers = isObj ? asList(h.covers) : [];
        var hMatched = Boolean(activePart && hCovers.indexOf(activePart) !== -1);
        var pressed = Boolean(state.activeClaimHighlight && state.activeClaimHighlight.kind !== "clause" && state.activeClaimHighlight.claimIdx === claimIdx && state.activeClaimHighlight.rowIdx === hIdx);
        var interactive = hLeanList.length > 0;
        html += '<div ' + (interactive ? 'role="button" tabindex="0" ' : "") +
          'class="lr-hyp-row' + (interactive ? " lr-hyp-row--interactive" : "") + (hMatched ? " lr-clause-row--matched" : "") + '"' +
          (interactive ? ' data-hyp-claim="' + claimIdx + '" data-hyp-idx="' + hIdx + '" data-hyp-decl="' + esc(hDecl) + '" aria-pressed="' + (pressed ? "true" : "false") + '"' : "") +
          (hMatched ? ' data-part-matched-hyp="1"' : "") + ">";
        if (hPaper) {
          var hPill = hCovers.length ? "Hypothesis (" + hCovers.join(", ") + ")" : "Paper";
          html += '<div class="lr-hyp-paper"><span class="lr-step-pill">' + esc(hPill) + "</span> " + formatProse(hPaper) + "</div>";
        }
        if (hLeanList.length) {
          html += '<code class="lr-trace-lean lr-hyp-lean">' + highlightLean(hLeanList.join("\n"), null) + "</code>";
        }
        if (hNote) {
          html += '<p class="lr-hyp-note">' + formatProse(hNote) + "</p>";
        }
        html += "</div>";
      });
      html += "</div></div>";
    }

    var claimKeyPrefix = "claim:" + (claim.id || claimIdx);
    var groupHlDecl = (activeHl && activeHl.declName) || traceState.traceDecl || null;
    var groupHlFrags = (activeHl && activeHl.declName) ? activeHl.fragments : (traceState.traceFrags || null);
    if (collapsedClaimDefs.length) {
      html += renderCollapsedDeclGroup(claimKeyPrefix + ":defs", "Definitions used in this claim", collapsedClaimDefs, {
        extraClass: "lr-group--definitions",
        groupKind: "definitions",
        traceDecl: groupHlDecl,
        traceFrags: groupHlFrags
      });
    }
    if (claimExamples.length) {
      html += renderCollapsedDeclGroup(claimKeyPrefix + ":examples", "Examples & counterexamples", claimExamples, {
        extraClass: "lr-group--examples",
        groupKind: "examples",
        note: "Checked in Lean to illustrate hypotheses or sharpness; not a proof of the printed claim.",
        traceDecl: groupHlDecl,
        traceFrags: groupHlFrags
      });
    }

    if (claim.review && typeof claim.review === "object") {
      var revBits = [];
      if (claim.review.verdict) revBits.push("verdict: " + claim.review.verdict);
      if (claim.review.date) revBits.push(claim.review.date);
      if (claim.review.reviewer) revBits.push("reviewer: " + claim.review.reviewer);
      if (claim.review.digest) revBits.push("digest " + String(claim.review.digest).slice(0, 12));
      if (revBits.length) {
        html += '<div class="lr-review-line">Correspondence review (separate from Lean kernel): ' + esc(revBits.join(" · ")) + "</div>";
      }
    }

    html += "</section>";
    return html;
  }

  // The declarations that a panel shows first when no structured `claims` list is present.
  // When explicit `statement` bindings exist on a verified record, show ONLY those principal statements
  // and keep definitions, examples, components, and support in separate collapsed controls.
  function leadingBindings(item, bindings) {
    if (item.status === "definition" || item.status === "convention" || item.status === "assumption") {
      var defOrAssump = bindings.filter(function (b) {
        return b.role === "definition" || b.role === "assumption" || b.role === "statement";
      });
      return defOrAssump.length ? defOrAssump : bindings;
    }
    var statements = bindings.filter(function (b) { return b.role === "statement"; });
    if (statements.length) return statements;
    var guided = item.explanation && item.explanation.trace && item.explanation.trace.length;
    var parts = bindings.filter(function (b) { return b.role === "component"; });
    if (!guided && parts.length) return parts;
    var primary = bindings.filter(isPrimaryBinding);
    return primary.length ? primary : bindings;
  }

  // The Lean statement that a row of the guided comparison refers to when it names none.
  function mainDeclarationName(item) {
    var first = (item.lean || []).filter(isPrimaryBinding)[0];
    return first ? first.name : null;
  }

  // What the signs and names in these Lean statements mean, in the order of the list.
  function renderNotation(bindings) {
    var list = state.corr.notation || [];
    if (!list.length || !state.declTexts || !bindings.length) return "";
    var code = bindings.map(function (b) { return (state.declTexts[b.name] || {}).signature || ""; }).join("\n");
    var rows = list.filter(function (entry) {
      return entry.match.some(function (sign) { return code.indexOf(sign) !== -1; });
    });
    if (!rows.length) return "";
    var html = '<details class="lr-details lr-notation"><summary>Lean notation used here (' + rows.length + ")</summary>";
    html += '<div class="lr-details-body"><dl class="lr-notation-list">';
    rows.forEach(function (entry) {
      html += "<div><dt><code>" + codeGlyphs(esc(entry.lean)) + "</code></dt><dd>" + typesetScripts(esc(entry.meaning)) + "</dd></div>";
    });
    html += "</dl></div></details>";
    return html;
  }

  function renderNote(title, text) {
    return '<section class="lr-section"><h3 class="lr-section-title">' + esc(title) + '</h3><div class="lr-guide-box"><p>' +
      formatProse(text) + "</p></div></section>";
  }

  function renderExplanation(item) {
    var exp = item.explanation;
    var proof = item.proof;
    var vocabRoute = (state.corr.vocabulary && state.corr.vocabulary.route) || {};
    var html = "";

    if (exp && (exp.reads || (exp.trace && exp.trace.length) || exp.quantifiers || exp.proof)) {
      html += '<section class="lr-section"><h3 class="lr-section-title">How the Lean statement matches the paper</h3>';
      if (exp.reads) {
        html += '<div class="lr-guide-box"><p>' + formatProse(exp.reads) + "</p>";
        if (exp.quantifiers) {
          html += '<div class="lr-guide-sub">Quantifiers &amp; scope</div><p>' + formatProse(exp.quantifiers) + "</p>";
        }
        if (exp.proof) {
          html += '<div class="lr-guide-sub">Proof route</div><p>' + formatProse(exp.proof) + "</p>";
        }
        html += "</div>";
      }

      if (exp.trace && exp.trace.length) {
        html += '<div class="lr-guide-sub">Phrase by phrase (select a row to see it in the Lean statement)</div>';
        html += '<div class="lr-trace-list">';
        var mainDecl = mainDeclarationName(item);
        exp.trace.forEach(function (row, idx) {
          var stepCls = "lr-trace-row--" + (row.step || "setting");
          var pressed = state.activeTraceIdx === idx ? "true" : "false";
          html += '<div role="button" tabindex="0" class="lr-trace-row ' + esc(stepCls) + '" data-trace-idx="' + idx + '" aria-pressed="' + pressed + '">';
          html += '<div class="lr-trace-head"><span class="lr-step-pill">' + esc(row.step || "step") + "</span>";
          if (row.paper) {
            html += '<span class="lr-trace-paper" data-quote="' + idx + '">“' + esc(row.paper) + '”</span>';
          } else {
            html += '<span class="lr-trace-paper--implicit">' + (row.step === "setting" ? "Setting of the paper, not repeated in the statement" :
              row.step === "addition" ? "Added in Lean" : "Notation of the Lean statement") + "</span>";
          }
          if (row.declaration && row.declaration !== mainDecl) {
            html += '<span class="lr-trace-decl">in <code>' + esc(row.declaration.split(".").pop()) + "</code></span>";
          }
          html += "</div>";
          if (row.lean && row.lean.length) {
            html += '<code class="lr-trace-lean">' + highlightLean(row.lean.join("\n"), null) + "</code>";
          }
          if (row.note) {
            html += '<p class="lr-trace-note">' + formatProse(row.note) + "</p>";
          }
          html += "</div>";
        });
        html += "</div>";
      }
      if (exp.see && exp.see.length) {
        html += '<div class="lr-guide-sub">See also</div><div class="lr-chips">';
        exp.see.forEach(function (sid) {
          var other = state.itemsById[sid];
          if (!other) return;
          html += '<button type="button" class="lr-chip ' + statusMeta(other).chipClass + '" data-follow-item="' + esc(sid) + '">' + esc(itemLabel(other)) + "</button>";
        });
        html += "</div>";
      }
      html += "</section>";
    } else if (proof && (proof.route || proof.difference)) {
      html += '<section class="lr-section"><h3 class="lr-section-title">Proof comparison</h3><div class="lr-guide-box">';
      if (proof.route && vocabRoute[proof.route]) {
        html += "<p><strong>" + esc(vocabRoute[proof.route]) + "</strong></p>";
      }
      if (proof.difference) {
        html += "<p>" + formatProse(proof.difference) + "</p>";
      }
      html += "</div></section>";
    }

    if (proof && proof.steps && proof.steps.length) {
      html += '<details class="lr-details"><summary>Printed proof steps comparison (' + proof.steps.length + ' steps)</summary>';
      html += '<div class="lr-details-body"><ul class="lr-steps">';
      proof.steps.forEach(function (st) {
        var yes = Boolean(st.checked);
        html +=
          '<li><span class="lr-step-mark ' + (yes ? "lr-step-mark--yes" : "lr-step-mark--no") + '" aria-label="' +
          (yes ? "Checked in Lean" : "Not separately formalized") + '">' + (yes ? "✓" : "–") + "</span>" +
          "<div>" + formatProse(st.step) + (st.note ? '<span class="lr-step-note">' + formatProse(st.note) + "</span>" : "") + "</div></li>";
      });
      html += "</ul></div></details>";
    }

    return html;
  }

  // The build has checked that every quoted phrase stands in the paper, without regard to spaces and to the
  // layout of formulas. The panel shows the phrase as the paper prints it, with copies of the paper's formulas.
  function canonical(text) {
    return text.normalize("NFKC").replace(/[\u2010-\u2015\u2212-]/g, "-").replace(/\u2225/g, "\u2016").replace(/[\s\u200b\u2060-\u2064\u00ad]+/g, "");
  }

  // The characters of a passage of the paper, each with its place, without the buttons of this reader.
  function passageCharacters(root) {
    var page = { text: "", places: [], nodes: [] };
    var walker = document.createTreeWalker(root, NodeFilter.SHOW_ELEMENT | NodeFilter.SHOW_TEXT, {
      acceptNode: function (node) {
        if (node.nodeType === Node.TEXT_NODE) return NodeFilter.FILTER_ACCEPT;
        return node.matches("script, style, annotation, button, .lr-assumption-header, .lr-equation-bar, .lr-trigger-wrap, .lr-part-end")
          ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_SKIP;
      }
    });
    while (walker.nextNode()) {
      var node = walker.currentNode;
      page.nodes.push(node);
      for (var i = 0; i < node.data.length; ) {
        var sign = String.fromCodePoint(node.data.codePointAt(i));
        var plain = canonical(sign);
        for (var k = 0; k < plain.length; k++) page.places.push({ node: node, start: i, end: i + sign.length });
        page.text += plain;
        i += sign.length;
      }
    }
    return page;
  }

  // The part of a formula that belongs to a quotation. A row of signs can be cut between two signs, and words can
  // be cut anywhere. A fraction, an index or the like is copied as a whole. The result is null if the quotation
  // would cut through one.
  function quotedFormula(element, quoted) {
    var whole = canonical(element.textContent).length;
    var inside = 0;
    quoted.forEach(function (part, node) { if (element.contains(node)) inside += part.count; });
    if (inside === whole) {
      var copy = element.cloneNode(true);
      [copy].concat(Array.prototype.slice.call(copy.querySelectorAll("[id]"))).forEach(function (el) { el.removeAttribute("id"); });
      return copy;
    }
    if (element.localName === "mtext" && element.childNodes.length === 1 && quoted.has(element.firstChild)) {
      var words = element.cloneNode(false), cut = quoted.get(element.firstChild);
      words.removeAttribute("id");
      words.textContent = element.firstChild.data.slice(cut.start, cut.end);
      return words;
    }
    var children = Array.prototype.slice.call(element.children);
    var touched = children.map(function (child) {
      return Array.from(quoted.keys()).some(function (node) { return child.contains(node); });
    });
    var first = touched.indexOf(true), last = touched.lastIndexOf(true);
    if (first < 0) return null;
    var row = /^(math|mrow|mstyle|mpadded|mtd)$/.test(element.localName);
    if (!row) return first === last ? quotedFormula(children[first], quoted) : null;
    var part = document.createElementNS(element.namespaceURI, element.localName === "math" ? "math" : "mrow");
    for (var i = first; i <= last; i++) {
      var piece = quotedFormula(children[i], quoted);
      if (!piece) return null;
      part.appendChild(piece);
    }
    return part;
  }

  function quotedNodes(page, phrase) {
    var wanted = canonical(phrase);
    for (var at = page.text.indexOf(wanted); wanted && at >= 0; at = page.text.indexOf(wanted, at + 1)) {
      var places = page.places.slice(at, at + wanted.length);
      var quoted = new Map();
      places.forEach(function (place) {
        var part = quoted.get(place.node) || { count: 0, start: place.start };
        part.count++;
        part.end = place.end;
        quoted.set(place.node, part);
      });
      var from = places[0], to = places[places.length - 1];
      var nodes = page.nodes.slice(page.nodes.indexOf(from.node), page.nodes.indexOf(to.node) + 1);
      var result = document.createDocumentFragment(), formula = null, block = null, complete = true;
      nodes.forEach(function (node) {
        var math = node.parentElement.closest("math");
        if (math) {
          if (math === formula || !complete) return;
          formula = math;
          var part = quotedFormula(math, quoted);
          complete = Boolean(part);
          if (part) {
            part.setAttribute("display", "inline");
            result.appendChild(part);
          }
          return;
        }
        var paragraph = node.parentElement.closest("p, li, dd, dt, td, figcaption, div");
        var words = node.data.slice(node === from.node ? from.start : 0, node === to.node ? to.end : undefined);
        result.appendChild(document.createTextNode((block && block !== paragraph ? " " : "") + words.replace(/\s+/g, " ")));
        block = paragraph;
      });
      if (complete) return result;
    }
    return null;
  }

  function typesetQuotations(item) {
    var trace = (item.explanation && item.explanation.trace) || [];
    var pages = {};
    state.panelBodyEl.querySelectorAll("[data-quote]").forEach(function (span) {
      var row = trace[Number(span.getAttribute("data-quote"))];
      var id = row.anchor || itemReadingContainer(item);
      var root = id && document.getElementById(id);
      if (!root) return;
      pages[id] = pages[id] || passageCharacters(root);
      var pieces = row.paper.split(" … ").map(function (phrase) { return quotedNodes(pages[id], phrase); });
      if (pieces.indexOf(null) >= 0) return;
      span.textContent = "“";
      pieces.forEach(function (piece, idx) {
        if (idx) span.appendChild(document.createTextNode(" … "));
        span.appendChild(piece);
      });
      span.appendChild(document.createTextNode("”"));
      span.setAttribute("data-quote-typeset", "");
    });
  }

  function renderDependenciesSection(item) {
    var uses = (item.uses || []).filter(function (id) { return Boolean(state.itemsById[id]); });
    var usedBy = (item.used_by || []).filter(function (id) { return Boolean(state.itemsById[id]); });
    var fromParent = false;
    if (!uses.length && !usedBy.length && (item.parent || item.covered_by)) {
      var parent = state.itemsById[item.parent || item.covered_by];
      if (parent) {
        uses = (parent.uses || []).filter(function (id) { return Boolean(state.itemsById[id]); });
        usedBy = (parent.used_by || []).filter(function (id) { return Boolean(state.itemsById[id]); });
        if (uses.length || usedBy.length) fromParent = true;
      }
    }
    if (!uses.length && !usedBy.length) return "";

    var isOpen = Boolean(state.openGroups["deps"]);
    var label = fromParent ? "Parent dependencies & reverse index" : "Dependencies & reverse index";
    var html = '<details class="lr-details lr-dependencies" data-group-key="deps" data-decl-group="dependencies"' + (isOpen ? " open" : "") + "><summary>" +
      esc(label) + " (" + uses.length + " used · " + usedBy.length + " reverse)</summary>";
    html += '<div class="lr-details-body">';

    if (uses.length) {
      html += '<div class="lr-guide-sub" style="margin-top:0;">Depends on (follow with Return navigation)</div><div class="lr-chips">';
      uses.forEach(function (uid) {
        var u = state.itemsById[uid];
        var sm = statusMeta(u);
        html += '<button type="button" class="lr-chip ' + sm.chipClass + '" data-follow-item="' + esc(uid) + '">' +
          esc(itemLabel(u)) + "</button>";
      });
      html += "</div>";
    }

    if (usedBy.length) {
      html += '<div class="lr-guide-sub">Used by (reverse index)</div><div class="lr-chips">';
      usedBy.slice(0, 40).forEach(function (rid) {
        var r = state.itemsById[rid];
        var sm = statusMeta(r);
        html += '<button type="button" class="lr-chip ' + sm.chipClass + '" data-follow-item="' + esc(rid) + '">' +
          esc(itemLabel(r)) + "</button>";
      });
      if (usedBy.length > 40) {
        html += '<span class="lr-chip" style="cursor:default;">+' + (usedBy.length - 40) + " more</span>";
      }
      html += "</div>";
    }

    html += "</div></details>";
    return html;
  }

  function renderEpistemicSection(item, effectiveDecls) {
    var leanMeta = state.corr.lean || {};
    var mapping = state.corr.mapping || {};
    var isNoDecl = item.status === "not-separate" || item.status === "excluded" || item.status === "not-formalized" || !effectiveDecls.length;
    var approved = new Set(leanMeta.approved_axioms || ["propext", "Classical.choice", "Quot.sound"]);

    var axiomsSet = new Set();
    var nonApproved = [];
    effectiveDecls.forEach(function (b) {
      var m = state.corr.declarations && state.corr.declarations[b.name];
      if (!m || !m.axioms) return;
      m.axioms.forEach(function (a) {
        axiomsSet.add(a);
        if (!approved.has(a) && nonApproved.indexOf(a) === -1) nonApproved.push(a);
      });
    });
    var axiomsList = Array.from(axiomsSet);
    var version = (leanMeta.toolchain || "lean4:v4.37.1").split(":").pop();

    var html = '<section class="lr-section"><h3 class="lr-section-title">Kernel check vs. mathematical judgment</h3>';
    html += '<div class="lr-epistemic-grid">';

    // Card 1: Lean kernel check
    html += '<div class="lr-epistemic-card ' + (isNoDecl ? "lr-epistemic-card--kernel-na" : "lr-epistemic-card--kernel") + '">';
    html += "<h4>1. Lean kernel check</h4>";
    if (isNoDecl) {
      var naMsg = item.status === "not-separate"
        ? "No separate Lean declaration states this proof display; inspect the linked theorem's declarations for the kernel check."
        : item.status === "excluded"
          ? "This item lies outside the scope of the Lean formalization and was not checked by the Lean kernel."
          : item.status === "not-formalized"
            ? "No Lean proof is recorded for this item; the Lean kernel did not check it."
            : "No Lean declaration is attached to this item.";
      html += "<p><strong>Not applicable to this item.</strong> " + esc(naMsg) + "</p>";
    } else {
      html += '<dl class="lr-kv">';
      html += "<dt>Toolchain</dt><dd>Lean " + esc(version) + "</dd>";
      html += "<dt>Axioms</dt><dd>" + (axiomsList.length
        ? "<code>" + esc(axiomsList.join(", ")) + "</code>" + (nonApproved.length ? " <strong>(non-standard)</strong>" : " (standard only)")
        : "Standard axioms") + "</dd>";
      if (leanMeta.modules) {
        var mappedTotal = mappedDeclarationCount();
        var declText = leanMeta.declarations
          ? leanMeta.declarations.toLocaleString() + " audited declarations" +
            (mappedTotal > 0 && mappedTotal !== leanMeta.declarations ? " (" + mappedTotal.toLocaleString() + " mapped)" : "")
          : (mappedTotal > 0 ? mappedTotal.toLocaleString() + " mapped declarations" : "");
        html += "<dt>Project</dt><dd>" + esc(leanMeta.modules.toLocaleString()) + " modules" + (declText ? " · " + esc(declText) : "") + "</dd>";
      }
      var replay = replaySummary();
      if (replay) {
        var stJudg = replay.standard.status === "passed"
          ? replay.standard.checkerList.map(function (k) {
              return k + ": " + replay.standard.judgements[k];
            }).join(", ")
          : "";
        if (replay.mode === "nanoda") {
          var nanodaDetail = replay.prior.status === "inconclusive"
            ? " — separate sandboxed Nanoda attempt on the same proof inputs; inconclusive outcomes (unavailable checker, timeout, or resource limit) are not counted as passed and do not block standard verification"
            : replay.prior.status === "failed"
              ? " — separate sandboxed Nanoda attempt on the same proof inputs; a logical rejection, mismatch, or invalid record requires investigation before sign-off"
              : replay.prior.status === "partial"
                ? " — separate sandboxed Nanoda attempt on the same proof inputs; incomplete evidence is not counted as passed"
                : " — separate sandboxed Nanoda attempt on the same proof inputs";
          html += '<dt>Standard replay of the recipient archive</dt><dd data-replay-role="routine-standard-kernel" data-replay-status="' + esc(replay.standard.status) + '">' +
            "<strong>" + esc(replay.standard.label) + "</strong>" +
            (stJudg ? " (" + esc(stJudg) + ")" : "") +
            " — single standard Lean kernel verdict from the recipient archive record. Separate policy: routine CI runs only one standard Lean kernel replay and verifies the recorded replay report against the distributed sources.</dd>";
          html += '<dt>Separate Nanoda attempt</dt><dd data-replay-role="prior-multi-kernel" data-replay-status="' + esc(replay.prior.status) + '">' +
            "<strong>" + esc(replay.prior.label) + "</strong>" +
            esc(nanodaDetail) +
            (replay.prior.href ? '; <a href="' + esc(replay.prior.href) + '">scrubbed replay report (JSON)</a>' : "") +
            ".</dd>";
        } else {
          var prJudg = replay.prior.status === "passed"
            ? replay.prior.checkerList.map(function (k) {
                return k + ": " + replay.prior.checkers[k];
              }).join(", ")
            : "";
          html += '<dt>Full multi-kernel replay</dt><dd data-replay-role="prior-multi-kernel" data-replay-status="' + esc(replay.prior.status) + '">' +
            "<strong>" + esc(replay.prior.label) + "</strong>" +
            (prJudg ? " (" + esc(prJudg) + ")" : "") +
            " — run once per distinct proof-input set" +
            (replay.prior.href ? '; <a href="' + esc(replay.prior.href) + '">scrubbed report (JSON)</a>' : "") +
            ".</dd>";
          html += '<dt>Standard replay of the recipient archive</dt><dd data-replay-role="routine-standard-kernel" data-replay-status="' + esc(replay.standard.status) + '">' +
            "<strong>" + esc(replay.standard.label) + "</strong>" +
            (stJudg ? " (" + esc(stJudg) + ")" : "") +
            " — single standard Lean kernel verdict from the recipient archive record. Separate policy: routine CI checks the recorded multi-kernel report against the distributed sources and runs only one standard Lean kernel replay without rerunning the full suite.</dd>";
        }
      }
      html += "</dl>";
    }
    var notes = (state.corr.vocabulary || {}).notes || {};
    var kernelNote = item.status === "definition" || item.status === "assumption" ? notes.definition : notes.kernel;
    if (!isNoDecl && kernelNote) html += '<p class="lr-epistemic-caption">' + esc(kernelNote) + "</p>";
    html += "</div>";

    // Card 2: Mathematical correspondence judgment
    var parentForMeta = (item.status === "covered" && item.covered_by && state.itemsById[item.covered_by]) || null;
    var effectiveRelation = item.relation || (parentForMeta && parentForMeta.relation) || null;
    var vocabRel = (state.corr.vocabulary && state.corr.vocabulary.relation) || {};
    html += '<div class="lr-epistemic-card lr-epistemic-card--review">';
    html += "<h4>2. Mathematical correspondence</h4>";
    html += '<dl class="lr-kv">';
    html += "<dt>Mapping</dt><dd>" + esc((mapping.edition || "") + " · v" + (mapping.version || "1.0")) + (mapping.date ? " (" + esc(mapping.date) + ")" : "") + "</dd>";
    if (effectiveRelation && effectiveRelation !== "none") {
      html += "<dt>Relation</dt><dd><strong>" + esc(effectiveRelation) + "</strong>" +
        (vocabRel[effectiveRelation] ? " (" + esc(vocabRel[effectiveRelation]) + ")" : "") + "</dd>";
    }
    if (typeof item.reviews === "number") {
      html += "<dt>Reviews</dt><dd>" + esc(item.reviews) + " independent review" + (item.reviews === 1 ? "" : "s") + " recorded</dd>";
    } else if (item.review || (parentForMeta && parentForMeta.review)) {
      html += "<dt>Review</dt><dd>" + esc(item.review || parentForMeta.review) + "</dd>";
    }
    var coverageRev = item.coverage || (parentForMeta && parentForMeta.coverage) || null;
    if (coverageRev && typeof coverageRev === "object") {
      var covBits = [];
      if (coverageRev.verdict) covBits.push(coverageRev.verdict);
      if (coverageRev.date) covBits.push(coverageRev.date);
      if (coverageRev.digest) covBits.push("digest " + String(coverageRev.digest).slice(0, 12));
      if (covBits.length) {
        html += "<dt>Coverage review</dt><dd>" + esc(covBits.join(" · ")) + "</dd>";
      }
    }
    if (item.proof && item.proof.route) {
      html += "<dt>Proof route</dt><dd>" + esc(item.proof.route) + "</dd>";
    }
    html += "</dl>";
    if (notes.review) html += '<p class="lr-epistemic-caption">' + esc(notes.review) + "</p>";
    html += "</div></div>";

    var quals = (item.qualifications && item.qualifications.length)
      ? item.qualifications
      : (parentForMeta && parentForMeta.qualifications && parentForMeta.qualifications.length ? parentForMeta.qualifications : null);
    if (quals && quals.length) {
      html += '<details class="lr-details" open><summary>Scope notes &amp; qualifications (' + quals.length + ")</summary>";
      html += '<div class="lr-details-body"><ul class="lr-guide-list" style="margin:0;">';
      quals.forEach(function (q) { html += "<li>" + formatProse(q) + "</li>"; });
      html += "</ul></div></details>";
    }

    if (leanMeta.libraries && leanMeta.libraries.length) {
      html += '<details class="lr-details"><summary>Build provenance &amp; pinned libraries (' + leanMeta.libraries.length + ")</summary>";
      html += '<div class="lr-details-body"><ul class="lr-reviews-list">';
      leanMeta.libraries.forEach(function (lib) {
        html += "<li><strong>" + esc(lib.name) + "</strong> (" + esc(lib.input || "") + " · <code>" +
          esc((lib.revision || "").slice(0, 9)) + "</code> · " + esc(lib.license || "") + ")" +
          (lib.patch ? '<br><span style="color:var(--muted);">Patch: <code>' + esc(lib.patch) + "</code></span>" : "") + "</li>";
      });
      html += "</ul></div></details>";
    }

    html += "</section>";
    return html;
  }

  function renderItemView(item) {
    var sm = statusMeta(item);
    var label = itemLabel(item);
    var activeEd = itemEditionInfo(item, state.edition);
    var unnumberedSec = (activeEd && !activeEd.label) ? editionSectionText(item, state.edition) : "";

    var headHtml = renderReturnBar();
    headHtml += '<div class="lr-head-top"><div>';
    headHtml += '<div class="lr-eyebrow"><span>' + esc(item.kind) + "</span>" +
      (unnumberedSec ? '<span class="lr-eyebrow-sec">' + esc(unnumberedSec) + "</span>" : "") +
      '<span class="lr-public-id">' + esc(item.id) + "</span></div>";
    var aliasLine = crossEditionSummary(item);
    headHtml += '<h2 class="lr-panel-title">' + formatPreview(label.charAt(0).toUpperCase() + label.slice(1)) +
      (item.title && item.title !== label ? " · " + formatPreview(item.title) : "") + "</h2>";
    if (aliasLine) {
      headHtml += '<div class="lr-alias-line">' + esc(aliasLine) + "</div>";
    }
    headHtml += "</div>";
    headHtml += '<div class="lr-head-controls">';
    headHtml += '<button type="button" class="lr-icon-btn lr-btn-wide" data-action="toggle-wide" aria-pressed="' + (state.wide ? "true" : "false") + '">' + (state.wide ? "Narrow" : "Wide") + "</button>";
    headHtml += '<button type="button" class="lr-icon-btn lr-icon-btn--close" data-action="close" aria-label="Close Lean inspector">×</button>';
    headHtml += "</div></div>";

    headHtml += '<div class="lr-status-row">';
    headHtml += '<span class="lr-status-pill ' + sm.pillClass + '">' + sm.icon + esc(sm.pillLabel) + "</span>";
    headHtml += '<div class="lr-action-row">';
    headHtml += '<button type="button" class="lr-icon-btn" data-action="copy-link">Copy link</button>';
    if (state.domById[item.id] || (item.parent && state.domById[item.parent]) || itemReadingAnchor(item)) {
      headHtml += '<button type="button" class="lr-icon-btn" data-action="locate-paper">Locate in paper</button>';
    }
    headHtml += '<button type="button" class="lr-icon-btn" data-action="open-index">Index</button>';
    headHtml += "</div></div>";

    headHtml += renderPartTabs(item);
    state.panelHeadEl.innerHTML = headHtml;

    var bodyHtml = "";
    bodyHtml += renderEditions(item, "item");

    // Status vocabulary note (from correspondence.vocabulary.status)
    if (sm.sentence && item.status !== "assumption" && item.status !== "not-separate" && item.status !== "excluded" && item.status !== "not-formalized") {
      bodyHtml += '<div class="lr-vocab-note">' + esc(sm.sentence) + "</div>";
    }

    var claimRes = resolveItemClaims(item);
    var resolvedClaims = claimRes.claims;
    var hasStructuredClaims = resolvedClaims.length > 0;

    // Special prominent callouts for Assumption, Not-separate Display, Excluded/Not-formalized, and Covered Part
    if (item.status === "assumption") {
      bodyHtml +=
        '<div class="lr-callout lr-callout--assumption">' +
        "<strong>Assumption — stated as a hypothesis, not proved</strong>" +
        "<p>" + esc(sm.sentence) + "</p>" +
        "</div>";
    } else if (item.status === "not-separate") {
      var exp = item.explanation || {};
      bodyHtml +=
        '<div class="lr-callout">' +
        "<strong>No separate Lean statement — formal proof takes another route</strong>" +
        "<p>" + formatProse(exp.reads || sm.sentence) + "</p>";
      if (exp.proof) {
        bodyHtml += "<p>" + formatProse(exp.proof) + "</p>";
      }
      if (exp.see && exp.see.length) {
        bodyHtml += '<div class="lr-chips" style="margin-top:8px;margin-bottom:0;">';
        exp.see.forEach(function (seeId) {
          var target = state.itemsById[seeId];
          if (!target) return;
          var primaryLbl = itemLabel(target);
          var otherLbls = [];
          availableEditions().forEach(function (ek) {
            var eInfo = itemEditionInfo(target, ek);
            if (eInfo && eInfo.label && eInfo.label !== primaryLbl && otherLbls.indexOf(eInfo.label) === -1) {
              otherLbls.push(eInfo.label);
            }
          });
          var lbl = primaryLbl + (otherLbls.length ? " / " + otherLbls.join(" / ") : "");
          bodyHtml += '<button type="button" class="lr-return-btn" data-follow-item="' + esc(seeId) + '">Inspect ' + esc(lbl) + " →</button>";
        });
        bodyHtml += "</div>";
      }
      bodyHtml += "</div>";
    } else if (item.status === "excluded" || item.status === "not-formalized") {
      var exHeading = item.status === "excluded"
        ? "Excluded from formalization — not checked in Lean"
        : "Not formalized — no Lean proof recorded";
      bodyHtml +=
        '<div class="lr-callout' + (item.status === "excluded" ? " lr-callout--neutral" : "") + '">' +
        "<strong>" + esc(exHeading) + "</strong>" +
        "<p>" + formatProse((item.explanation && item.explanation.reads) || sm.sentence) + "</p>" +
        "</div>";
    } else if (item.status === "covered" && item.covered_by && state.itemsById[item.covered_by]) {
      var whole = state.itemsById[item.covered_by];
      var hasOwnBindings = Boolean(item.lean && item.lean.length);
      var covNote = hasStructuredClaims
        ? "Showing the principal Lean statement(s), hypotheses, and implication for this part."
        : (hasOwnBindings
          ? "Showing this part's bound Lean statement(s) below."
          : sm.sentence + " The principal declarations of " + itemLabel(whole) + " are shown below.");
      bodyHtml +=
        '<div class="lr-callout lr-callout--assumption">' +
        "<strong>" + (hasStructuredClaims ? "Part of " : "Covered by ") + esc(itemLabel(whole)) + "</strong>" +
        "<p>" + esc(covNote) + "</p>" +
        '<p><button type="button" class="lr-return-btn" data-follow-item="' + esc(whole.id) + '">Open full ' + esc(itemLabel(whole)) + " record →</button></p>" +
        "</div>";
    }

    // A numbered result has its own explanation or structured claims, which restate it in words
    if (item.statement && !hasStructuredClaims && !(item.explanation && item.explanation.reads)) {
      bodyHtml += renderNote("In words", item.statement);
    }

    // The selected row of the guided comparison: its fragments and the Lean statement that contains them
    var traceFrags = null, traceDecl = null;
    if (state.activeTraceIdx !== null && item.explanation && item.explanation.trace && item.explanation.trace[state.activeTraceIdx]) {
      var activeRow = item.explanation.trace[state.activeTraceIdx];
      traceFrags = activeRow.lean || null;
      traceDecl = activeRow.declaration || mainDeclarationName(item);
    }

    // Determine effective declarations (own, covered parent's, or aggregated primary statements for a `parts` container)
    var effectiveDecls = item.lean || [];
    if (item.status === "covered" && !effectiveDecls.length && item.covered_by && state.itemsById[item.covered_by]) {
      effectiveDecls = state.itemsById[item.covered_by].lean || [];
    } else if (item.parts && item.parts.length) {
      // Show clickable part cards whenever a record has printed parts (both `parts` and multi-part `verified` parents)
      bodyHtml += '<section class="lr-section"><h3 class="lr-section-title">Parts of ' + esc(label) + " (" + item.parts.length + ")</h3>";
      bodyHtml += '<ul class="lr-index-list">';
      var seen = new Set();
      var agg = [];
      item.parts.forEach(function (pid) {
        var child = state.itemsById[pid];
        if (!child) return;
        var csm = statusMeta(child);
        var childClaims = resolveItemClaims(child).claims;
        var previewText = (childClaims.length && (childClaims[0].printed || childClaims[0].title)) ||
          (child.explanation && child.explanation.reads) || child.statement || "";
        var principalHints = [];
        if (childClaims.length) {
          childClaims.forEach(function (cc) {
            asList(cc.principal).forEach(function (p) {
              var n = (normalizeDeclEntry(p, "statement") || {}).name;
              if (n && principalHints.indexOf(n) === -1) principalHints.push(n);
            });
          });
        }
        bodyHtml +=
          '<li><button type="button" class="lr-index-item" data-switch-part="' + esc(pid) + '">' +
          '<span class="lr-index-item-top"><span class="lr-index-item-label">' + formatPreview(itemLabel(child)) + "</span>" +
          '<span class="lr-status-pill ' + csm.pillClass + '" style="font-size:11px;padding:1px 8px;">' + esc(csm.buttonLabel) + "</span></span>" +
          (previewText ? '<span class="lr-index-item-words">' + formatPreview(previewText) + "</span>" : "") +
          (principalHints.length ? '<span class="lr-index-item-meta">Principal: <code>' + esc(principalHints.slice(0, 2).map(function (n) { return n.split(".").pop(); }).join(", ")) + (principalHints.length > 2 ? " +" + (principalHints.length - 2) : "") + "</code></span>" : "") +
          "</button></li>";
        if (item.status === "parts") {
          var childStatements = (child.lean || []).filter(function (d) { return d.role === "statement"; });
          var childAgg = childStatements.length ? childStatements : (child.lean || []).filter(isPrimaryBinding);
          childAgg.forEach(function (d) {
            if (!seen.has(d.name)) {
              seen.add(d.name);
              agg.push(d);
            }
          });
        }
      });
      bodyHtml += "</ul></section>";
      if (item.status === "parts") effectiveDecls = agg;
    }

    if (hasStructuredClaims) {
      var singleClaim = resolvedClaims.length === 1;
      var shownClaimPrincipalNames = new Set();
      var shownClaimDefNames = new Set();
      var shownClaimExampleNames = new Set();
      var notationDeclMap = new Set();
      var notationDecls = [];

      resolvedClaims.forEach(function (claim, cIdx) {
        bodyHtml += renderClaimBlock(claim, cIdx, item, singleClaim, claimRes.activePart, {
          traceDecl: traceDecl,
          traceFrags: traceFrags
        });
        asList(claim.principal).forEach(function (p) {
          var norm = normalizeDeclEntry(p, "statement");
          if (norm) {
            shownClaimPrincipalNames.add(norm.name);
            if (!notationDeclMap.has(norm.name)) {
              notationDeclMap.add(norm.name);
              notationDecls.push(norm);
            }
          }
        });
        asList(claim.definitions).forEach(function (d) {
          var norm = normalizeDeclEntry(d, "definition");
          if (norm) {
            shownClaimDefNames.add(norm.name);
            if (!notationDeclMap.has(norm.name)) {
              notationDeclMap.add(norm.name);
              notationDecls.push(norm);
            }
          }
        });
        asList(claim.examples).forEach(function (e) {
          var norm = normalizeDeclEntry(e, "example");
          if (norm) shownClaimExampleNames.add(norm.name);
        });
      });

      var itemNotationHtml = renderNotation(notationDecls);
      if (itemNotationHtml) {
        bodyHtml += '<section class="lr-section">' + itemNotationHtml + "</section>";
      }

      // Collect non-principal declarations from the item (or its parent for a covered part) into separate collapsed controls
      var poolDecls = effectiveDecls.length ? effectiveDecls : ((claimRes.sourceItem && claimRes.sourceItem.lean) || []);
      var extraDefs = [];
      var extraExamples = [];
      var proofComponents = [];
      var furtherSupport = [];
      var pooledNames = new Set();
      poolDecls.forEach(function (b) {
        if (shownClaimPrincipalNames.has(b.name)) return;
        if (b.role === "definition") {
          if (!shownClaimDefNames.has(b.name)) { extraDefs.push(b); pooledNames.add(b.name); }
        } else if (b.role === "example" || b.role === "counterexample") {
          if (!shownClaimExampleNames.has(b.name)) { extraExamples.push(b); pooledNames.add(b.name); }
        } else if (b.role === "component") {
          proofComponents.push(b); pooledNames.add(b.name);
        } else if (b.role === "support") {
          furtherSupport.push(b); pooledNames.add(b.name);
        } else if (b.role === "statement") {
          if (!claimRes.fromParent) { furtherSupport.push(b); pooledNames.add(b.name); }
        } else {
          furtherSupport.push(b); pooledNames.add(b.name);
        }
      });
      // Also include any declaration quoted by an explanation.trace row if not already present on the panel
      ((item.explanation && item.explanation.trace) || []).forEach(function (row) {
        var rname = row && row.declaration;
        if (!rname || !(state.corr.declarations || {})[rname]) return;
        if (shownClaimPrincipalNames.has(rname) || shownClaimDefNames.has(rname) || shownClaimExampleNames.has(rname) || pooledNames.has(rname)) return;
        pooledNames.add(rname);
        var dm = state.corr.declarations[rname];
        if (dm && dm.kind === "definition") {
          extraDefs.push({ name: rname, role: "definition", note: "Used in the statements above." });
        } else {
          furtherSupport.push({ name: rname, role: "support", note: "Used in the statements above." });
        }
      });

      if (extraDefs.length) {
        bodyHtml += renderCollapsedDeclGroup("defs", "Definitions referenced by this record", extraDefs, {
          extraClass: "lr-group--definitions",
          groupKind: "definitions",
          traceDecl: traceDecl,
          traceFrags: traceFrags
        });
      }
      if (extraExamples.length) {
        bodyHtml += renderCollapsedDeclGroup("examples", "Examples & counterexamples", extraExamples, {
          extraClass: "lr-group--examples",
          groupKind: "examples",
          note: "Checked in Lean to illustrate hypotheses or sharpness; not a proof of the printed claim.",
          traceDecl: traceDecl,
          traceFrags: traceFrags
        });
      }
      if (proofComponents.length) {
        bodyHtml += renderCollapsedDeclGroup("components", "Proof-closure dependencies", proofComponents, {
          extraClass: "lr-section--further lr-group--components",
          groupKind: "components",
          note: "Declarations occurring in the Lean proof closures of the principal statement(s).",
          traceDecl: traceDecl,
          traceFrags: traceFrags
        });
      }
      if (furtherSupport.length) {
        bodyHtml += renderCollapsedDeclGroup("support", "Supporting & further checked facts", furtherSupport, {
          extraClass: "lr-group--support",
          groupKind: "support",
          traceDecl: traceDecl,
          traceFrags: traceFrags
        });
      }

      if (item.status !== "not-separate") {
        bodyHtml += renderExplanation(item);
      }
    } else {
      var otherDecls = [];
      if (effectiveDecls.length) {
        var mainDecls = leadingBindings(item, effectiveDecls);
        otherDecls = effectiveDecls.filter(function (d) { return mainDecls.indexOf(d) === -1; });
        // A definition that a row of the guided comparison quotes, although the record does not list it
        ((item.explanation && item.explanation.trace) || []).forEach(function (row) {
          if (!row.declaration || !(state.corr.declarations || {})[row.declaration]) return;
          if (effectiveDecls.concat(otherDecls).some(function (d) { return d.name === row.declaration; })) return;
          otherDecls.push({ name: row.declaration, role: "support", note: "Used in the statements above." });
        });
        var allDefs = mainDecls.every(function (d) { return d.role === "definition"; });
        var mainHeading = allDefs
          ? (mainDecls.length === 1 ? "Lean definition" : "Lean definitions (" + mainDecls.length + ")")
          : (mainDecls.length === 1 ? "Lean statement" : "Lean statements (" + mainDecls.length + ")");
        var shownMain = mainDecls.slice(0, state.mainDeclLimit);
        if (traceDecl && !shownMain.some(function (b) { return b.name === traceDecl; })) {
          var traceBinding = mainDecls.find(function (b) { return b.name === traceDecl; });
          if (traceBinding) shownMain = shownMain.concat([traceBinding]);
        }
        bodyHtml += '<section class="lr-section"><h3 class="lr-section-title">' + mainHeading + "</h3>";
        shownMain.forEach(function (binding, idx) {
          var maxExpand = isPrimaryBinding(binding) ? 3 : 2;
          var expandMain = (binding.name === traceDecl) || (idx < maxExpand && (isPrimaryBinding(binding) || idx === 0 || mainDecls.length <= 2));
          bodyHtml += renderDeclarationCard(binding, idx, binding.name === traceDecl ? traceFrags : null, expandMain);
        });
        if (mainDecls.length > state.mainDeclLimit) {
          bodyHtml += '<button type="button" class="lr-more-btn" data-action="more-main-decls">Show more declarations (' + (mainDecls.length - state.mainDeclLimit) + " remaining)</button>";
        }
        bodyHtml += renderNotation(shownMain);
        bodyHtml += "</section>";
      }

      // Render explanation / trace (skip duplicate `reads`/`proof` already shown inside the not-separate banner)
      if (item.status !== "not-separate") {
        bodyHtml += renderExplanation(item);
      }

      if (otherDecls && otherDecls.length) {
        var otherDefs = otherDecls.filter(function (b) { return b.role === "definition"; });
        var otherExamples = otherDecls.filter(function (b) { return b.role === "example" || b.role === "counterexample"; });
        var otherRest = otherDecls.filter(function (b) { return b.role !== "definition" && b.role !== "example" && b.role !== "counterexample"; });
        if (otherDefs.length) {
          bodyHtml += renderCollapsedDeclGroup("defs", "Definitions used", otherDefs, {
            extraClass: "lr-group--definitions",
            groupKind: "definitions",
            traceDecl: traceDecl,
            traceFrags: traceFrags
          });
        }
        if (otherExamples.length) {
          bodyHtml += renderCollapsedDeclGroup("examples", "Examples & counterexamples", otherExamples, {
            extraClass: "lr-group--examples",
            groupKind: "examples",
            note: "Checked in Lean to illustrate hypotheses or sharpness; not a proof of the printed claim.",
            traceDecl: traceDecl,
            traceFrags: traceFrags
          });
        }
        if (otherRest.length) {
          bodyHtml += renderCollapsedDeclGroup("further", "Further Lean declarations", otherRest, {
            extraClass: "lr-section--further",
            groupKind: "further",
            traceDecl: traceDecl,
            traceFrags: traceFrags
          });
        }
      }
    }

    bodyHtml += renderDependenciesSection(item);
    var epistemicDecls = effectiveDecls;
    if (hasStructuredClaims && !epistemicDecls.length) {
      epistemicDecls = [];
      resolvedClaims.forEach(function (c) {
        asList(c.principal).forEach(function (p) {
          var norm = normalizeDeclEntry(p, "statement");
          if (norm) epistemicDecls.push(norm);
        });
        if (!asList(c.principal).length) {
          asList(c.definitions).forEach(function (d) {
            var norm = normalizeDeclEntry(d, "definition");
            if (norm) epistemicDecls.push(norm);
          });
        }
      });
    }
    bodyHtml += renderEpistemicSection(item, epistemicDecls);

    state.panelBodyEl.innerHTML = bodyHtml;
    typesetQuotations(item);
    bindPanelEvents(item, null);
    ensureFocusInPanelOnMobile();
  }

  function passageRecords(passage) {
    return (passage.items || []).map(function (id) { return state.itemsById[id]; }).filter(Boolean);
  }

  // Most passages have one record, which already gives the claim in words.
  function passageOwnText(passage) {
    if (!passage.text || passageRecords(passage).some(function (it) { return it.statement === passage.text; })) return "";
    return passage.text;
  }

  function renderPassageView(passage) {
    var psm = passageStatusMeta(passage);
    var label = passageLabel(passage);
    var sec = editionSectionText(passage, state.edition);
    var anchor = itemReadingAnchor(passage);

    var headHtml = renderReturnBar();
    headHtml += '<div class="lr-head-top"><div>';
    headHtml += '<div class="lr-eyebrow"><span>passage</span>' +
      (sec ? '<span class="lr-eyebrow-sec">' + esc(sec) + "</span>" : "") +
      '<span class="lr-public-id">' + esc(passage.id) + "</span></div>";
    headHtml += '<h2 class="lr-panel-title">' + formatPreview(label) + "</h2>";
    headHtml += "</div>";
    headHtml += '<div class="lr-head-controls">';
    headHtml += '<button type="button" class="lr-icon-btn lr-btn-wide" data-action="toggle-wide" aria-pressed="' + (state.wide ? "true" : "false") + '">' + (state.wide ? "Narrow" : "Wide") + "</button>";
    headHtml += '<button type="button" class="lr-icon-btn lr-icon-btn--close" data-action="close" aria-label="Close Lean inspector">×</button>';
    headHtml += "</div></div>";

    headHtml += '<div class="lr-status-row">';
    headHtml += '<span class="lr-status-pill ' + psm.pillClass + '">' + psm.icon + esc(psm.pillLabel) + "</span>";
    headHtml += '<div class="lr-action-row">';
    headHtml += '<button type="button" class="lr-icon-btn" data-action="copy-link">Copy link</button>';
    if (anchor) {
      headHtml += '<button type="button" class="lr-icon-btn" data-action="locate-paper">Locate in paper</button>';
    }
    headHtml += '<button type="button" class="lr-icon-btn" data-action="open-index">Index</button>';
    headHtml += "</div></div>";
    state.panelHeadEl.innerHTML = headHtml;

    var bodyHtml = "";
    bodyHtml += renderEditions(passage, "passage");

    if (passage.same_as && state.itemsById[passage.same_as]) {
      var sameItem = state.itemsById[passage.same_as];
      bodyHtml +=
        '<div class="lr-callout">' +
        "<strong>Full record available: " + esc(itemLabel(sameItem)) + "</strong>" +
        '<p>This passage corresponds to item <code>' + esc(sameItem.id) + "</code>.</p>" +
        '<p><button type="button" class="lr-return-btn" data-follow-item="' + esc(sameItem.id) + '">Inspect ' + esc(itemLabel(sameItem)) + " →</button></p>" +
        "</div>";
    }

    var ownText = passageOwnText(passage);
    if (ownText) bodyHtml += renderNote("In words", ownText);

    var linked = passageRecords(passage);
    if (linked.length) {
      bodyHtml += '<section class="lr-section"><h3 class="lr-section-title">Lean records for this passage (' + linked.length + ")</h3>";
      bodyHtml += '<ul class="lr-index-list lr-passage-records">';
      linked.forEach(function (it) {
        var sm = statusMeta(it);
        var itSec = editionSectionText(it, state.edition);
        var words = (it.explanation && it.explanation.reads) || it.statement || "";
        bodyHtml +=
          '<li><button type="button" class="lr-index-item" data-follow-item="' + esc(it.id) + '">' +
          '<span class="lr-index-item-top"><span class="lr-index-item-label">' + formatPreview(itemLabel(it)) + "</span>" +
          '<span class="lr-status-pill ' + sm.pillClass + '" style="font-size:11px;padding:1px 8px;">' + esc(sm.buttonLabel) + "</span></span>" +
          (words ? '<span class="lr-index-item-words">' + formatPreview(words) + "</span>" : "") +
          '<span class="lr-index-item-meta"><code>' + esc(it.id) + "</code>" +
          (itSec ? " · " + esc(itSec) : "") + "</span></button></li>";
      });
      bodyHtml += "</ul></section>";
    }

    if (passage.note) {
      var noteHeading = passage.status === "formalized"
        ? "What is formalized"
        : linked.length
          ? "What is formalized and what stays open"
          : "Why there is no Lean statement";
      bodyHtml += renderNote(noteHeading, passage.note);
    }

    state.panelBodyEl.innerHTML = bodyHtml;
    state.panelBodyEl.scrollTop = 0;
    bindPanelEvents(null, passage);
    ensureFocusInPanelOnMobile();
  }

  function renderDeclView(declName) {
    var meta = (state.corr.declarations && state.corr.declarations[declName]) || null;
    var textRec = (state.declTexts && state.declTexts[declName]) || null;
    var shortName = declName.split(".").pop();

    var headHtml = renderReturnBar();
    headHtml += '<div class="lr-head-top"><div>';
    headHtml += '<div class="lr-eyebrow"><span>Lean ' + esc((meta && meta.kind) || "declaration") + '</span><span class="lr-public-id">' + esc(shortName) + "</span></div>";
    headHtml += '<h2 class="lr-panel-title">' + esc(shortName) + "</h2>";
    headHtml += "</div>";
    headHtml += '<div class="lr-head-controls">';
    headHtml += '<button type="button" class="lr-icon-btn lr-icon-btn--close" data-action="close" aria-label="Close Lean inspector">×</button>';
    headHtml += "</div></div>";
    headHtml += '<div class="lr-status-row"><code class="lr-decl-name">' + esc(declName) + "</code>";
    headHtml += '<div class="lr-action-row"><button type="button" class="lr-icon-btn" data-action="copy-decl-link">Copy link</button><button type="button" class="lr-icon-btn" data-copy-decl="' + esc(declName) + '">Copy name</button></div></div>';
    state.panelHeadEl.innerHTML = headHtml;

    var bodyHtml = "";
    bodyHtml += renderDeclarationCard({
      name: declName,
      role: (meta && meta.kind === "definition") ? "definition" : "statement",
      relation: ""
    }, 0, null);

    // Reverse index: declarations[name].items
    var linkedItems = (meta && meta.items) || [];
    if (linkedItems.length) {
      bodyHtml += '<section class="lr-section"><h3 class="lr-section-title">Paper statements using this declaration (' + linkedItems.length + ')</h3><div class="lr-chips">';
      linkedItems.forEach(function (ref) {
        var it = state.itemsById[ref.id];
        if (!it) return;
        var sm = statusMeta(it);
        bodyHtml += '<button type="button" class="lr-chip ' + sm.chipClass + '" data-follow-item="' + esc(ref.id) + '">' +
          esc(itemLabel(it)) + (ref.role ? " (" + esc(ref.role) + ")" : "") + "</button>";
      });
      bodyHtml += "</div></section>";
    }

    if (meta && meta.type_sha256) {
      bodyHtml += '<div class="lr-vocab-note">Kernel type SHA-256: <code>' + esc(meta.type_sha256) + "</code></div>";
    }

    state.panelBodyEl.innerHTML = bodyHtml;
    state.panelBodyEl.scrollTop = 0;
    bindPanelEvents(null, null);
    ensureFocusInPanelOnMobile();
  }

  function renderItemEditionChips(item, matchedEditions) {
    var eds = availableEditions();
    var matchedSet = {};
    (matchedEditions || []).forEach(function (m) { matchedSet[m.edition] = m.level; });
    var hasQueryMatch = Object.keys(matchedSet).length > 0;
    var hasAnyLabel = eds.some(function (ek) {
      var info = itemEditionInfo(item, ek);
      return Boolean(info && info.label);
    });
    if (!hasQueryMatch && !hasAnyLabel) return "";
    // When not searching, only show edition chips if the item differs across editions or is omitted from an edition
    if (!hasQueryMatch) {
      var labels = [];
      var hasAbsent = false;
      eds.forEach(function (ek) {
        var info = itemEditionInfo(item, ek);
        if (!info) { hasAbsent = true; return; }
        if (info.label && labels.indexOf(info.label) === -1) labels.push(info.label);
      });
      if (labels.length <= 1 && !hasAbsent) return "";
    }
    var pills = [];
    eds.forEach(function (ek) {
      var info = itemEditionInfo(item, ek);
      var name = editionName(ek);
      var isMatch = Boolean(matchedSet[ek]);
      if (!info) {
        pills.push('<span class="lr-ed-chip lr-ed-chip--absent">' + esc(name) + ": not included</span>");
        return;
      }
      var place = editionPlaceText(info) || "included";
      var pg = info.page ? " · p.\u00a0" + info.page : "";
      var cls = "lr-ed-chip" + (isMatch ? " lr-ed-chip--match" : "");
      pills.push('<span class="' + cls + '">' + (isMatch ? "Matches " : "") + esc(name) + ": <strong>" + esc(place) + "</strong>" + pg + "</span>");
    });
    return pills.length ? '<span class="lr-index-editions">' + pills.join("") + "</span>" : "";
  }

  function renderIndexView() {
    var counts = state.corr.counts || {};
    var leanMeta = state.corr.lean || {};
    var version = (leanMeta.toolchain || "lean4:v4.37.1").split(":").pop().replace(/^v/, "");

    var headHtml = renderReturnBar();
    headHtml += '<div class="lr-head-top"><div>';
    headHtml += '<div class="lr-eyebrow"><span>Verification index</span><span class="lr-public-id">Lean ' + esc(version) + "</span></div>";
    headHtml += '<h2 class="lr-panel-title">Statements, passages &amp; Lean declarations</h2>';
    headHtml += "</div>";
    headHtml += '<div class="lr-head-controls">';
    headHtml += '<button type="button" class="lr-icon-btn lr-icon-btn--close" data-action="close" aria-label="Close Lean inspector">×</button>';
    headHtml += "</div></div>";
    state.panelHeadEl.innerHTML = headHtml;

    var q = state.indexQuery.trim().toLowerCase();
    var bodyHtml = "";

    var countPills = [];
    if (counts.verified_records !== undefined) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.verified_records) + "</strong> verified</span>");
    }
    if (counts.definitions) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.definitions) + "</strong> " + (counts.definitions === 1 ? "definition" : "definitions") + "</span>");
    }
    if (counts.assumptions) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.assumptions) + "</strong> " + (counts.assumptions === 1 ? "assumption" : "assumptions") + "</span>");
    }
    if (counts.displays_without_separate_proof) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.displays_without_separate_proof) + "</strong> " + (counts.displays_without_separate_proof === 1 ? "alternate-route display" : "alternate-route displays") + "</span>");
    }
    var excludedCount = typeof counts.excluded === "number" ? counts.excluded : state.itemOrder.filter(function (id) {
      var st = state.itemsById[id].status;
      return !state.itemsById[id].part && (st === "excluded" || st === "not-formalized");
    }).length;
    if (excludedCount) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(excludedCount) + "</strong> excluded</span>");
    }
    if (counts.parts) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.parts) + "</strong> " + (counts.parts === 1 ? "part link" : "part links") + "</span>");
    }
    if (counts.passages) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(counts.passages) + "</strong> " + (counts.passages === 1 ? "passage" : "passages") + "</span>");
    }
    var idxMappedCount = mappedDeclarationCount();
    if (idxMappedCount) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(idxMappedCount.toLocaleString()) + "</strong> mapped declarations</span>");
    }
    if (leanMeta.declarations && leanMeta.declarations !== idxMappedCount) {
      countPills.push('<span class="lr-edition-pill"><strong>' + esc(leanMeta.declarations.toLocaleString()) + "</strong> audited project declarations</span>");
    }
    bodyHtml +=
      '<div class="lr-editions">' +
      '<span class="lr-editions-label">Release accounting (separate counts, no double counting)</span>' +
      countPills.join("") +
      "</div>";

    var idxReplay = replaySummary();
    if (idxReplay) {
      if (idxReplay.mode === "nanoda") {
        var idxNanodaLink = idxReplay.prior.href
          ? ' · <a href="' + esc(idxReplay.prior.href) + '">Standard + Nanoda replay report (JSON)</a>'
          : "";
        var idxNanodaSuffix = idxReplay.prior.status === "inconclusive"
          ? " (not counted as passed)"
          : "";
        bodyHtml +=
          '<div class="lr-editions" data-replay-index="1" data-replay-mode="nanoda">' +
          '<span class="lr-editions-label">Kernel replay (standard replay of the recipient archive &amp; separate Nanoda attempt; routine CI is standard-only)</span>' +
          '<span class="lr-edition-pill" data-replay-role="routine-standard-kernel" data-replay-status="' + esc(idxReplay.standard.status) + '">' +
          "Standard replay of the recipient archive (single kernel): <strong>" + esc(idxReplay.standard.label) + "</strong></span>" +
          '<span class="lr-edition-pill" data-replay-role="prior-multi-kernel" data-replay-status="' + esc(idxReplay.prior.status) + '">' +
          "Separate Nanoda attempt: <strong>" + esc(idxReplay.prior.label) + "</strong>" + esc(idxNanodaSuffix) + idxNanodaLink + "</span>" +
          "</div>";
      } else {
        var idxPriorLink = idxReplay.prior.href
          ? ' · <a href="' + esc(idxReplay.prior.href) + '">Full multi-kernel replay report (JSON)</a>'
          : "";
        bodyHtml +=
          '<div class="lr-editions" data-replay-index="1" data-replay-mode="multi-kernel">' +
          '<span class="lr-editions-label">Kernel replay (full multi-kernel suite vs. standard replay of the recipient archive; routine CI runs one standard replay)</span>' +
          '<span class="lr-edition-pill" data-replay-role="prior-multi-kernel" data-replay-status="' + esc(idxReplay.prior.status) + '">' +
          "Full multi-kernel replay (once per proof-input set): <strong>" + esc(idxReplay.prior.label) + "</strong>" + idxPriorLink + "</span>" +
          '<span class="lr-edition-pill" data-replay-role="routine-standard-kernel" data-replay-status="' + esc(idxReplay.standard.status) + '">' +
          "Standard replay of the recipient archive (single kernel): <strong>" + esc(idxReplay.standard.label) + "</strong></span>" +
          "</div>";
      }
    }

    bodyHtml += '<div class="lr-index-tabs" role="tablist" aria-label="Index views">';
    [
      { id: "items", label: "Statements & claims (" + state.itemOrder.length + ")" },
      { id: "passages", label: "Passages (" + (state.corr.passages || []).length + ")" },
      { id: "declarations", label: "Mapped Lean declarations (" + Object.keys(state.corr.declarations || {}).length + ")" }
    ].forEach(function (t) {
      bodyHtml += '<button type="button" role="tab" class="lr-tab" data-index-tab="' + t.id + '" aria-selected="' +
        (state.indexTab === t.id ? "true" : "false") + '">' + esc(t.label) + "</button>";
    });
    bodyHtml += "</div>";

    var eds = availableEditions();
    var sampleHints = sampleLookupExamples();
    var searchPlaceholder = "Search printed numbers across " + eds.map(editionName).join(" / ") +
      (sampleHints.length ? " (e.g. " + sampleHints.join(", ") + ")" : "") + ", passage, or Lean name…";

    bodyHtml += '<div class="lr-search-row">';
    bodyHtml += '<label class="sr-only" for="lr-index-search">Search index</label>';
    bodyHtml += '<input id="lr-index-search" class="lr-search-input" type="search" placeholder="' + esc(searchPlaceholder) + '" value="' + esc(state.indexQuery) + '">';

    if (state.indexTab === "items") {
      var hasExplained = state.itemOrder.some(function (id) { return Boolean(state.itemsById[id].explanation); });
      var hasExcludedItems = state.itemOrder.some(function (id) {
        var it = state.itemsById[id];
        return it.status === "excluded" || it.status === "not-formalized" || (it.status === "parts" && hasUnverifiedPart(it));
      });
      var filterSpecs = [
        { id: "all", label: "All" },
        { id: "anchored", label: "Anchored in paper" }
      ];
      if (hasExplained) filterSpecs.push({ id: "explained", label: "Guided walkthroughs" });
      filterSpecs.push({ id: "verified", label: "Lean verified" });
      filterSpecs.push({ id: "special", label: "Assumptions / definitions / alternate" });
      if (hasExcludedItems) filterSpecs.push({ id: "excluded", label: "Excluded / not formalized" });

      bodyHtml += '<div class="lr-filters">';
      filterSpecs.forEach(function (flt) {
        bodyHtml += '<button type="button" class="lr-filter-btn" data-filter="' + flt.id + '" aria-pressed="' +
          (state.indexFilter === flt.id ? "true" : "false") + '">' + esc(flt.label) + "</button>";
      });
      bodyHtml += "</div></div>";

      var searchRes = searchItems(state.indexQuery, state.indexFilter);
      var matched = searchRes.hits;

      if (searchRes.collisionKind === "cross-edition") {
        bodyHtml +=
          '<div class="lr-callout lr-collision-note" role="note">' +
          "<strong>Same printed number in different editions</strong>" +
          "<p>“" + esc(state.indexQuery.trim()) + "” refers to different claims depending on the edition. Check the highlighted edition on each entry below.</p>" +
          "</div>";
      } else if (searchRes.collisionKind === "multi-statement") {
        bodyHtml +=
          '<div class="lr-callout lr-collision-note" role="note">' +
          "<strong>Multiple statements match this number</strong>" +
          "<p>Check the statement kind and edition label on each entry below.</p>" +
          "</div>";
      }

      bodyHtml += '<p style="margin:0 0 8px;font-size:12px;color:var(--muted);">Showing ' +
        Math.min(matched.length, state.indexLimit) + " of " + matched.length + " matching items.</p>";
      bodyHtml += '<ul class="lr-index-list">';
      matched.slice(0, state.indexLimit).forEach(function (hit) {
        var it = hit.item;
        var sm = statusMeta(it);
        var decls = (it.lean || []).slice(0, 2).map(function (d) { return d.name.split(".").pop(); }).join(", ");
        var edR = itemEditionInfo(it, state.edition);
        var secPart = (edR && !edR.label) ? editionSectionText(it, state.edition) : "";
        var edChipsHtml = renderItemEditionChips(it, hit.matchedEditions);
        bodyHtml +=
          '<li><button type="button" class="lr-index-item" data-index-open-item="' + esc(it.id) + '">' +
          '<span class="lr-index-item-top"><span class="lr-index-item-label">' + formatPreview(itemLabel(it)) +
          (it.title && it.title !== itemLabel(it) ? " · " + formatPreview(it.title) : "") + "</span>" +
          '<span class="lr-status-pill ' + sm.pillClass + '" style="font-size:11px;padding:1px 8px;">' + esc(sm.buttonLabel) + "</span></span>" +
          edChipsHtml +
          '<span class="lr-index-item-meta"><code>' + esc(it.id) + "</code>" +
          (secPart ? " · " + esc(secPart) : "") +
          (decls ? " · <code>" + esc(decls) + "</code>" : "") +
          (it.explanation ? " · <strong>guided trace</strong>" : "") + "</span></button></li>";
      });
      bodyHtml += "</ul>";
      if (matched.length > state.indexLimit) {
        bodyHtml += '<button type="button" class="lr-more-btn" data-action="show-more">Show more (' + (matched.length - state.indexLimit) + " remaining)</button>";
      }
    } else if (state.indexTab === "passages") {
      var pStatuses = {};
      (state.corr.passages || []).forEach(function (p) { pStatuses[p.status || "formalized"] = true; });
      if (Object.keys(pStatuses).length > 1) {
        bodyHtml += '<div class="lr-filters">';
        [
          { id: "all", label: "All" },
          { id: "formalized", label: "Formalized" },
          { id: "not-formalized", label: "Not formalized" },
          { id: "excluded", label: "Excluded / open" }
        ].forEach(function (pf) {
          if (pf.id !== "all" && !pStatuses[pf.id]) return;
          bodyHtml += '<button type="button" class="lr-filter-btn" data-passage-filter="' + pf.id + '" aria-pressed="' +
            (state.passageFilter === pf.id ? "true" : "false") + '">' + esc(pf.label) + "</button>";
        });
        bodyHtml += "</div>";
      }
      bodyHtml += "</div>";
      var passages = (state.corr.passages || []).filter(function (p) {
        if (state.passageFilter !== "all" && (p.status || "formalized") !== state.passageFilter) return false;
        if (!q) return true;
        var edTexts = [];
        if (p.editions) {
          eds.forEach(function (ek) {
            var e = p.editions[ek];
            if (!e) return;
            edTexts.push(editionName(ek), editionPlaceText(e));
            if (e.section && e.section.title) edTexts.push(e.section.title);
          });
        }
        return [p.id, p.title, p.text, p.note, p.status, edTexts.join(" "), (p.items || []).join(" ")].join(" ").toLowerCase().indexOf(q) !== -1;
      });
      bodyHtml += '<p style="margin:0 0 8px;font-size:12px;color:var(--muted);">Showing ' +
        Math.min(passages.length, state.indexLimit) + " of " + passages.length + " unnumbered passage records.</p>";
      bodyHtml += '<ul class="lr-index-list">';
      passages.slice(0, state.indexLimit).forEach(function (p) {
        var edBits = [];
        if (p.editions) {
          eds.forEach(function (ek) {
            var e = p.editions[ek];
            if (!e) return;
            var place = editionPlaceText(e) || "included";
            var pg = e.page ? " (p. " + e.page + ")" : "";
            if (ek === state.edition) edBits.push(place + pg);
            else edBits.push(editionName(ek) + ": " + place + pg);
          });
        }
        var pMeta = passageStatusMeta(p);
        bodyHtml += '<li class="lr-passage-card">';
        bodyHtml += '<button type="button" class="lr-passage-open" data-follow-passage="' + esc(p.id) + '">' +
          '<span class="lr-index-item-label">' + formatPreview(passageLabel(p)) + "</span>" +
          '<span class="lr-role-tag ' + pMeta.tagClass + '">' + esc(pMeta.pillLabel) + "</span></button>";
        bodyHtml += '<span class="lr-index-item-meta"><code>' + esc(p.id) + "</code>" +
          (edBits.length ? " · " + esc(edBits.join(" · ")) : "") + "</span>";
        if (p.text) bodyHtml += '<span class="lr-index-item-meta lr-passage-summary">' + formatProse(p.text) + "</span>";
        if (p.items && p.items.length) {
          bodyHtml += '<div class="lr-chips" style="margin:2px 0 0;">';
          p.items.forEach(function (iid) {
            var target = state.itemsById[iid];
            if (!target) return;
            var tsm = statusMeta(target);
            bodyHtml += '<button type="button" class="lr-chip ' + tsm.chipClass + '" data-index-open-item="' + esc(iid) + '">' + esc(itemLabel(target)) + "</button>";
          });
          bodyHtml += "</div>";
        }
        bodyHtml += "</li>";
      });
      bodyHtml += "</ul>";
      if (passages.length > state.indexLimit) {
        bodyHtml += '<button type="button" class="lr-more-btn" data-action="show-more">Show more (' + (passages.length - state.indexLimit) + " remaining)</button>";
      }
    } else {
      bodyHtml += "</div>";
      var allDecls = Object.keys(state.corr.declarations || {});
      var matchedDecls = allDecls.filter(function (name) {
        if (!q) return true;
        var m = state.corr.declarations[name];
        return (name + " " + (m.module || "") + " " + (m.path || "")).toLowerCase().indexOf(q) !== -1;
      });
      bodyHtml += '<p style="margin:0 0 8px;font-size:12px;color:var(--muted);">Showing ' +
        Math.min(matchedDecls.length, state.indexLimit) + " of " + matchedDecls.length + " Lean declarations.</p>";
      bodyHtml += '<ul class="lr-index-list">';
      matchedDecls.slice(0, state.indexLimit).forEach(function (name) {
        var m = state.corr.declarations[name];
        var itemCount = (m.items || []).length;
        bodyHtml +=
          '<li><button type="button" class="lr-index-item" data-follow-decl="' + esc(name) + '">' +
          '<span class="lr-index-item-top"><code class="lr-decl-name">' + esc(name) + "</code>" +
          '<span class="lr-role-tag lr-role-tag--component">' + esc(m.kind || "decl") + "</span></span>" +
          '<span class="lr-index-item-meta">' + esc(m.path || m.module || "") + (m.line ? ":" + esc(m.line) : "") +
          (itemCount ? " · mapped to " + itemCount + " item" + (itemCount === 1 ? "" : "s") : "") + "</span></button></li>";
      });
      bodyHtml += "</ul>";
      if (matchedDecls.length > state.indexLimit) {
        bodyHtml += '<button type="button" class="lr-more-btn" data-action="show-more">Show more (' + (matchedDecls.length - state.indexLimit) + " remaining)</button>";
      }
    }

    state.panelBodyEl.innerHTML = bodyHtml;
    bindPanelEvents(null, null);

    var searchInput = state.panelBodyEl.querySelector("#lr-index-search");
    if (searchInput) {
      searchInput.addEventListener("input", function () {
        state.indexQuery = searchInput.value;
        state.indexLimit = 60;
        var pos = searchInput.selectionStart;
        renderIndexView();
        var next = state.panelBodyEl.querySelector("#lr-index-search");
        if (next) { next.focus(); try { next.setSelectionRange(pos, pos); } catch (e) {} }
      });
    }
    ensureFocusInPanelOnMobile();
  }

  function bindTokenRefs(container) {
    container.querySelectorAll("[data-follow-decl]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var dname = btn.getAttribute("data-follow-decl");
        pushCurrentToStack();
        openDecl(dname, { pushHistory: true });
      });
    });
  }

  function bindPanelEvents(item, passage) {
    var root = state.panelEl;
    var activeRecord = item || passage || null;

    root.querySelectorAll('[data-action="close"]').forEach(function (btn) {
      btn.addEventListener("click", function () { closePanel({ pushHistory: true }); });
    });

    root.querySelectorAll('[data-action="toggle-wide"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.wide = !state.wide;
        state.panelEl.classList.toggle("lr-panel--wide", state.wide);
        btn.setAttribute("aria-pressed", state.wide ? "true" : "false");
        btn.textContent = state.wide ? "Narrow" : "Wide";
      });
    });

    root.querySelectorAll('[data-action="copy-link"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!activeRecord) return;
        var url = canonicalUrlFor("lean-" + encodeURIComponent(activeRecord.id));
        var lbl = item ? itemLabel(item) : passageLabel(passage);
        copyText(url, "Link to " + lbl);
        var orig = btn.textContent;
        btn.textContent = "Copied";
        window.setTimeout(function () { btn.textContent = orig; }, 1600);
      });
    });

    root.querySelectorAll('[data-action="copy-decl-link"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!state.activeDecl) return;
        var url = canonicalUrlFor("lean-decl-" + encodeURIComponent(state.activeDecl));
        copyText(url, "Link to " + state.activeDecl);
        var orig = btn.textContent;
        btn.textContent = "Copied";
        window.setTimeout(function () { btn.textContent = orig; }, 1600);
      });
    });

    root.querySelectorAll('[data-action="locate-paper"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!activeRecord) return;
        highlightPaperElement(activeRecord, true, false);
        var lbl = item ? itemLabel(item) : passageLabel(passage);
        if (isMobileSheet()) {
          var trg = item && state.triggersById[item.id] && state.triggersById[item.id][0];
          closePanel({ pushHistory: true, keepHighlight: true, focusTarget: trg || state.openerEl });
        }
        announce("Scrolled to " + lbl + " in the paper.");
      });
    });

    root.querySelectorAll('[data-action="open-index"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        pushCurrentToStack();
        openIndex(null, { preserveStack: true, pushHistory: true, query: "", tab: "items", filter: "all" });
      });
    });

    root.querySelectorAll('[data-action="nav-back"]').forEach(function (btn) {
      btn.addEventListener("click", function () { navigateBackInPanel(); });
    });

    root.querySelectorAll('[data-action="nav-origin"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!state.origin) return;
        var orig = state.origin;
        state.navStack = [];
        if (orig.viewMode === "passage") {
          openPassage(orig.id, { scrollToPaper: true, resetTrail: true, pushHistory: true });
        } else {
          openItem(orig.id, { scrollToPaper: true, resetTrail: true, pushHistory: true });
        }
      });
    });

    root.querySelectorAll("[data-switch-part]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var pid = btn.getAttribute("data-switch-part");
        openItem(pid, { scrollToPaper: true, resetTrail: false, pushHistory: true, isPartSwitch: true });
      });
    });

    root.querySelectorAll("[data-follow-item]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var fid = btn.getAttribute("data-follow-item");
        pushCurrentToStack();
        openItem(fid, { scrollToPaper: true, resetTrail: false, pushHistory: true });
      });
    });

    root.querySelectorAll("[data-follow-passage]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var pid = btn.getAttribute("data-follow-passage");
        pushCurrentToStack();
        openPassage(pid, { scrollToPaper: true, resetTrail: false, pushHistory: true });
      });
    });

    root.querySelectorAll("[data-index-open-item]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var fid = btn.getAttribute("data-index-open-item");
        pushCurrentToStack();
        openItem(fid, { scrollToPaper: true, resetTrail: false, pushHistory: true });
      });
    });

    bindTokenRefs(root);

    root.querySelectorAll("[data-trace-idx]").forEach(function (rowEl) {
      function toggleTrace() {
        if (!item) return;
        var idx = parseInt(rowEl.getAttribute("data-trace-idx"), 10);
        state.activeTraceIdx = state.activeTraceIdx === idx ? null : idx;
        state.activeClaimHighlight = null;
        var scrollPos = state.panelBodyEl.scrollTop;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
        var hit = state.panelBodyEl.querySelector(".lr-trace-hit");
        if (hit && state.activeTraceIdx !== null) {
          try { hit.scrollIntoView({ behavior: "smooth", block: "nearest", inline: "nearest" }); } catch (e) {}
        }
      }
      rowEl.addEventListener("click", function (ev) {
        if (ev.target && ev.target.closest("button, a")) return;
        toggleTrace();
      });
      rowEl.addEventListener("keydown", function (ev) {
        if (ev.target !== rowEl) return;
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          toggleTrace();
        }
      });
    });

    root.querySelectorAll("[data-decl-toggle]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var dname = btn.getAttribute("data-decl-toggle");
        state.declViewPref[dname] = btn.getAttribute("data-mode");
        var scrollPos = state.panelBodyEl.scrollTop;
        if (state.viewMode === "item" && item) renderItemView(item);
        else if (state.viewMode === "decl" && state.activeDecl) renderDeclView(state.activeDecl);
        state.panelBodyEl.scrollTop = scrollPos;
      });
    });

    root.querySelectorAll("[data-copy-decl]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        var dname = btn.getAttribute("data-copy-decl");
        copyText(dname, dname);
        var orig = btn.textContent;
        btn.textContent = "Copied";
        window.setTimeout(function () { btn.textContent = orig; }, 1400);
      });
    });

    root.querySelectorAll("[data-index-tab]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.indexTab = btn.getAttribute("data-index-tab");
        state.indexLimit = 60;
        renderIndexView();
      });
    });

    root.querySelectorAll("[data-filter]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.indexFilter = btn.getAttribute("data-filter");
        state.indexLimit = 60;
        renderIndexView();
      });
    });

    root.querySelectorAll("[data-passage-filter]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.passageFilter = btn.getAttribute("data-passage-filter");
        state.indexLimit = 60;
        renderIndexView();
      });
    });

    root.querySelectorAll('[data-action="show-more"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.indexLimit += 80;
        renderIndexView();
      });
    });

    root.querySelectorAll('[data-action="more-main-decls"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!item) return;
        var scrollPos = state.panelBodyEl.scrollTop;
        state.mainDeclLimit += 20;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
      });
    });

    root.querySelectorAll("[data-clause-claim]").forEach(function (rowEl) {
      function toggleClause() {
        if (!item) return;
        var claimIdx = parseInt(rowEl.getAttribute("data-clause-claim"), 10);
        var pIdx = parseInt(rowEl.getAttribute("data-clause-pidx"), 10);
        var clauseIdx = parseInt(rowEl.getAttribute("data-clause-idx"), 10);
        var declName = rowEl.getAttribute("data-clause-decl") || "";
        var cur = state.activeClaimHighlight;
        if (cur && cur.kind === "clause" && cur.claimIdx === claimIdx && cur.pIdx === pIdx && cur.clauseIdx === clauseIdx) {
          state.activeClaimHighlight = null;
        } else {
          state.activeTraceIdx = null;
          var claimObj = resolveItemClaims(item).claims[claimIdx];
          var pObj = claimObj && asList(claimObj.principal)[pIdx];
          var clObj = pObj && typeof pObj === "object" && Array.isArray(pObj.clauses) ? pObj.clauses[clauseIdx] : null;
          var frags = clObj ? asList(clObj.lean) : [];
          state.activeClaimHighlight = {
            kind: "clause",
            claimIdx: claimIdx,
            pIdx: pIdx,
            clauseIdx: clauseIdx,
            declName: declName,
            fragments: frags
          };
        }
        var scrollPos = state.panelBodyEl.scrollTop;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
        var hit = state.panelBodyEl.querySelector(".lr-trace-hit");
        if (hit && state.activeClaimHighlight) {
          try { hit.scrollIntoView({ behavior: "smooth", block: "nearest", inline: "nearest" }); } catch (e) {}
        }
      }
      rowEl.addEventListener("click", function (ev) {
        if (ev.target && ev.target.closest("button, a")) return;
        toggleClause();
      });
      rowEl.addEventListener("keydown", function (ev) {
        if (ev.target !== rowEl) return;
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          toggleClause();
        }
      });
    });

    root.querySelectorAll("[data-hyp-claim]").forEach(function (rowEl) {
      function toggleHyp() {
        if (!item) return;
        var claimIdx = parseInt(rowEl.getAttribute("data-hyp-claim"), 10);
        var rowIdx = parseInt(rowEl.getAttribute("data-hyp-idx"), 10);
        var declName = rowEl.getAttribute("data-hyp-decl") || "";
        var cur = state.activeClaimHighlight;
        if (cur && cur.kind !== "clause" && cur.claimIdx === claimIdx && cur.rowIdx === rowIdx) {
          state.activeClaimHighlight = null;
        } else {
          state.activeTraceIdx = null;
          var claimObj = resolveItemClaims(item).claims[claimIdx];
          var frags = [];
          if (rowIdx === -1) {
            var conclObj = claimObj && claimObj.conclusion;
            frags = conclObj && typeof conclObj === "object" ? asList(conclObj.lean) : [];
          } else {
            var hypObj = claimObj && asList(claimObj.hypotheses)[rowIdx];
            frags = hypObj && typeof hypObj === "object" ? asList(hypObj.lean) : [];
          }
          state.activeClaimHighlight = {
            kind: "hyp",
            claimIdx: claimIdx,
            rowIdx: rowIdx,
            declName: declName,
            fragments: frags
          };
        }
        var scrollPos = state.panelBodyEl.scrollTop;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
        var hit = state.panelBodyEl.querySelector(".lr-trace-hit");
        if (hit && state.activeClaimHighlight) {
          try { hit.scrollIntoView({ behavior: "smooth", block: "nearest", inline: "nearest" }); } catch (e) {}
        }
      }
      rowEl.addEventListener("click", function (ev) {
        if (ev.target && ev.target.closest("button, a")) return;
        toggleHyp();
      });
      rowEl.addEventListener("keydown", function (ev) {
        if (ev.target !== rowEl) return;
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          toggleHyp();
        }
      });
    });

    root.querySelectorAll("details[data-group-key]").forEach(function (det) {
      det.addEventListener("toggle", function () {
        state.openGroups[det.getAttribute("data-group-key")] = det.open;
      });
    });

    root.querySelectorAll("[data-more-group]").forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!item) return;
        var key = btn.getAttribute("data-more-group");
        var scrollPos = state.panelBodyEl.scrollTop;
        state.openGroups[key] = true;
        state.groupLimits[key] = (state.groupLimits[key] || 10) + 20;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
      });
    });

    root.querySelectorAll('[data-action="more-other-decls"]').forEach(function (btn) {
      btn.addEventListener("click", function () {
        if (!item) return;
        var scrollPos = state.panelBodyEl.scrollTop;
        state.otherDeclLimit += 20;
        renderItemView(item);
        state.panelBodyEl.scrollTop = scrollPos;
      });
    });

    // Lazy rendering of collapsed signatures
    root.querySelectorAll("details[data-lazy-sig]").forEach(function (det) {
      det.addEventListener("toggle", function () {
        if (!det.open || det.getAttribute("data-rendered") === "1") return;
        var dname = det.getAttribute("data-lazy-sig");
        var slot = det.querySelector(".lr-lazy-slot");
        ensureDeclTexts().then(function (texts) {
          var rec = texts[dname];
          if (!rec || !slot) return;
          var pref = state.declViewPref[dname] || "source";
          var hasSig = Boolean(rec.signature);
          var hasType = Boolean(rec.type);
          var code = (pref === "type" && hasType) ? rec.type : (rec.signature || rec.type || "");
          slot.innerHTML =
            (rec.doc ? '<div class="lr-decl-doc" style="margin:0 12px 6px;">' + formatDoc(rec.doc) + "</div>" : "") +
            '<div class="lr-code-toolbar"><div class="lr-code-tabs">' +
            (hasSig ? '<button type="button" class="lr-code-toggle" data-lazy-toggle="' + esc(dname) + '" data-mode="source" aria-pressed="' + (pref !== "type" ? "true" : "false") + '">Lean signature</button>' : "") +
            (hasType ? '<button type="button" class="lr-code-toggle" data-lazy-toggle="' + esc(dname) + '" data-mode="type" aria-pressed="' + (pref === "type" ? "true" : "false") + '">Kernel type</button>' : "") +
            '</div><button type="button" class="lr-code-toggle" data-copy-decl="' + esc(dname) + '">Copy name</button></div>' +
            '<pre class="lr-code' + (pref === "type" ? " lr-code--wrap" : "") + '"><code>' + highlightLean(code, dname) + "</code></pre>";
          det.setAttribute("data-rendered", "1");
          bindTokenRefs(slot);
          slot.querySelectorAll("[data-lazy-toggle]").forEach(function (b) {
            b.addEventListener("click", function () {
              state.declViewPref[dname] = b.getAttribute("data-mode");
              det.setAttribute("data-rendered", "0");
              det.dispatchEvent(new Event("toggle"));
            });
          });
          slot.querySelectorAll("[data-copy-decl]").forEach(function (b) {
            b.addEventListener("click", function () {
              copyText(dname, dname);
              var orig = b.textContent;
              b.textContent = "Copied";
              window.setTimeout(function () { b.textContent = orig; }, 1400);
            });
          });
        });
      });
    });

    // Lazy rendering of collapsed proofs (fetches proofs.json only on first expansion!)
    root.querySelectorAll("details[data-lazy-proof]").forEach(function (det) {
      det.addEventListener("toggle", function () {
        if (!det.open || det.getAttribute("data-rendered") === "1") return;
        var dname = det.getAttribute("data-lazy-proof");
        var slot = det.querySelector(".lr-lazy-slot");
        if (slot) slot.innerHTML = '<div class="lr-decl-meta" style="padding-bottom:10px;">Loading Lean proof…</div>';
        ensureProofTexts().then(function (proofs) {
          var body = proofs[dname];
          if (!slot) return;
          if (body) {
            slot.innerHTML = '<pre class="lr-code lr-code--proof"><code>' + highlightLean(body, dname) + "</code></pre>";
            det.setAttribute("data-rendered", "1");
            bindTokenRefs(slot);
          } else {
            slot.innerHTML = '<div class="lr-decl-meta" style="padding-bottom:10px;">Proof body is available in the full Lean source archive.</div>';
            det.setAttribute("data-rendered", "1");
          }
        });
      });
    });
  }

  function pushCurrentToStack() {
    if (state.viewMode === "item" && state.activeId) {
      var cur = state.itemsById[state.activeId];
      state.navStack.push({
        viewMode: "item",
        id: state.activeId,
        label: cur ? itemLabel(cur) : state.activeId
      });
    } else if (state.viewMode === "passage" && state.activePassage) {
      var curP = state.passagesById[state.activePassage];
      state.navStack.push({
        viewMode: "passage",
        id: state.activePassage,
        label: curP ? passageLabel(curP) : state.activePassage
      });
    } else if (state.viewMode === "decl" && state.activeDecl) {
      state.navStack.push({
        viewMode: "decl",
        decl: state.activeDecl,
        label: state.activeDecl.split(".").pop()
      });
    } else if (state.viewMode === "index") {
      state.navStack.push({ viewMode: "index", label: "Index" });
    }
  }

  function navigateBackInPanel() {
    var prev = state.navStack.pop();
    if (!prev) {
      closePanel({ pushHistory: true });
      return;
    }
    if (prev.viewMode === "item") {
      openItem(prev.id, { scrollToPaper: true, resetTrail: false, pushHistory: true });
    } else if (prev.viewMode === "passage") {
      openPassage(prev.id, { scrollToPaper: true, resetTrail: false, pushHistory: true });
    } else if (prev.viewMode === "decl") {
      openDecl(prev.decl, { pushHistory: true });
    } else if (prev.viewMode === "index") {
      openIndex(null, { preserveStack: true, pushHistory: true });
    }
  }

  function openItem(itemId, opts) {
    opts = opts || {};
    var item = state.itemsById[itemId];
    if (!item) return false;

    captureOpener(opts.opener);
    if (opts.resetTrail) {
      state.navStack = [];
      state.origin = { viewMode: "item", id: item.id, label: itemLabel(item) };
    } else if (!state.origin) {
      state.origin = { viewMode: "item", id: item.id, label: itemLabel(item) };
    }

    state.viewMode = "item";
    state.activeId = item.id;
    state.activePassage = null;
    state.activeDecl = null;
    state.activeTraceIdx = null;
    state.activeClaimHighlight = null;
    state.mainDeclLimit = 10;
    state.otherDeclLimit = 10;
    state.groupLimits = {};
    state.openGroups = {};

    document.body.classList.add("lr-panel-open");
    void state.panelEl.offsetWidth;
    syncModalState();
    setExpandedTrigger(item.id);
    renderItemView(item);
    state.panelBodyEl.scrollTop = 0;
    highlightPaperElement(item, Boolean(opts.scrollToPaper), Boolean(opts.instant));

    if (opts.pushHistory) {
      updateHash("lean-" + encodeURIComponent(item.id), !opts.isPartSwitch);
    }

    state.panelEl.focus({ preventScroll: true });
    announce("Opened Lean evidence for " + itemLabel(item) + ".");

    // Load declaration signatures if not yet fetched, then refresh cleanly
    if (state.declTexts === null) {
      ensureDeclTexts().then(function () {
        if (state.viewMode === "item" && state.activeId === item.id) {
          var scrollPos = state.panelBodyEl.scrollTop;
          renderItemView(item);
          state.panelBodyEl.scrollTop = scrollPos;
        }
      });
    }
    return true;
  }

  function openPassage(passageId, opts) {
    opts = opts || {};
    var passage = state.passagesById[passageId];
    if (!passage) return false;

    captureOpener(opts.opener);
    if (opts.resetTrail) {
      state.navStack = [];
      state.origin = { viewMode: "passage", id: passage.id, label: passageLabel(passage) };
    } else if (!state.origin) {
      state.origin = { viewMode: "passage", id: passage.id, label: passageLabel(passage) };
    }

    state.viewMode = "passage";
    state.activeId = null;
    state.activePassage = passage.id;
    state.activeDecl = null;
    state.activeTraceIdx = null;
    state.activeClaimHighlight = null;

    document.body.classList.add("lr-panel-open");
    void state.panelEl.offsetWidth;
    syncModalState();
    setExpandedTrigger(null);
    renderPassageView(passage);
    highlightPaperElement(passage, Boolean(opts.scrollToPaper), Boolean(opts.instant));

    if (opts.pushHistory) {
      updateHash("lean-" + encodeURIComponent(passage.id), true);
    }
    state.panelEl.focus({ preventScroll: true });
    announce("Opened passage " + passageLabel(passage) + ".");
    return true;
  }

  function openDecl(declName, opts) {
    opts = opts || {};
    captureOpener(opts.opener);
    state.viewMode = "decl";
    state.activeDecl = declName;
    state.activeId = null;
    state.activePassage = null;
    state.activeTraceIdx = null;
    state.activeClaimHighlight = null;

    document.body.classList.add("lr-panel-open");
    void state.panelEl.offsetWidth;
    syncModalState();
    setExpandedTrigger(null);
    renderDeclView(declName);

    if (opts.pushHistory) {
      updateHash("lean-decl-" + encodeURIComponent(declName), true);
    }
    state.panelEl.focus({ preventScroll: true });
    announce("Opened Lean declaration " + declName + ".");

    if (state.declTexts === null) {
      ensureDeclTexts().then(function () {
        if (state.viewMode === "decl" && state.activeDecl === declName) {
          renderDeclView(declName);
        }
      });
    }
  }

  function openIndex(opener, opts) {
    opts = opts || {};
    captureOpener(opener);
    if (!opts.preserveStack) {
      state.navStack = [];
      state.origin = null;
    }
    if (opts.query !== undefined) {
      state.indexQuery = opts.query;
      state.indexLimit = 60;
    }
    if (opts.tab !== undefined) state.indexTab = opts.tab;
    if (opts.filter !== undefined) state.indexFilter = opts.filter;
    state.viewMode = "index";
    state.activeId = null;
    state.activePassage = null;
    state.activeDecl = null;
    state.activeTraceIdx = null;
    state.activeClaimHighlight = null;

    document.body.classList.add("lr-panel-open");
    void state.panelEl.offsetWidth;
    syncModalState();
    setExpandedTrigger(null);
    renderIndexView();

    if (opts.pushHistory !== false) {
      updateHash("lean-index", true);
    }
    state.panelEl.focus({ preventScroll: true });
    announce("Opened verification index.");
  }

  function closePanel(opts) {
    opts = opts || {};
    state.viewMode = "closed";
    state.activeId = null;
    state.activePassage = null;
    state.activeDecl = null;
    state.activeTraceIdx = null;
    state.activeClaimHighlight = null;
    state.navStack = [];
    state.origin = null;

    document.body.classList.remove("lr-panel-open");
    syncModalState();
    setExpandedTrigger(null);
    if (!opts.keepHighlight) highlightPaperElement(null, false, false);
    if (opts.pushHistory) updateHash("", true);
    var restore = opts.focusTarget || state.openerEl;
    state.openerEl = null;
    if (restore && restore.isConnected && restore.getClientRects().length > 0 && typeof restore.focus === "function") {
      try { restore.focus({ preventScroll: true }); } catch (e) {}
    } else if (restore) {
      var fallback = document.getElementById("lr-open-index");
      if (fallback && typeof fallback.focus === "function") {
        try { fallback.focus({ preventScroll: true }); } catch (e) {}
      }
    }
    announce("Closed Lean verification inspector.");
  }

  function applyHashFromLocation(ev) {
    if (state.suppressHash || !state.corr) return;
    if (ev && ev.state && Array.isArray(ev.state.lrStack)) {
      state.navStack = ev.state.lrStack.map(function (s) { return Object.assign({}, s); });
      state.origin = ev.state.lrOrigin ? Object.assign({}, ev.state.lrOrigin) : null;
    }
    var raw = (window.location.hash || "").replace(/^#/, "");
    if (!raw) {
      if (state.viewMode !== "closed") closePanel({ pushHistory: false });
      return;
    }
    if (raw === "lean-index" || raw === "index") {
      openIndex(null, { preserveStack: Boolean(state.navStack.length), pushHistory: false });
      if (!ev) updateHash("lean-index", false);
      return;
    }
    if (raw.indexOf("lean-decl-") === 0) {
      var dname = decodeURIComponent(raw.slice(10));
      openDecl(dname, { pushHistory: false });
      if (!ev) updateHash(raw, false);
      return;
    }
    var targetId = null;
    if (raw.indexOf("lean-") === 0) targetId = decodeURIComponent(raw.slice(5));
    else if (raw.indexOf("stmt=") === 0) targetId = decodeURIComponent(raw.slice(5));
    else if (state.itemsById[raw] || state.passagesById[raw]) targetId = raw;

    if (targetId && state.itemsById[targetId]) {
      if (state.navStack.length && state.navStack[state.navStack.length - 1].id === targetId) {
        state.navStack.pop();
      }
      openItem(targetId, { scrollToPaper: true, instant: !ev, resetTrail: false, pushHistory: false });
      if (!ev) updateHash("lean-" + encodeURIComponent(targetId), false);
    } else if (targetId && state.passagesById[targetId]) {
      if (state.navStack.length && state.navStack[state.navStack.length - 1].id === targetId) {
        state.navStack.pop();
      }
      openPassage(targetId, { scrollToPaper: true, instant: !ev, resetTrail: false, pushHistory: false });
      if (!ev) updateHash("lean-" + encodeURIComponent(targetId), false);
    }
  }

  function init() {
    state.edition = metaContent("lean-reader-edition", "reading");
    state.hasProofs = Boolean(metaContent("lean-reader-proofs", ""));
    var pdfsRaw = metaContent("lean-reader-pdfs", "");
    if (pdfsRaw) {
      try { state.pdfs = JSON.parse(pdfsRaw); } catch (e) { state.pdfs = {}; }
    }

    createPanelShell();
    var corrUrl = metaContent("lean-reader-correspondence", "correspondence.json");
    var verUrl = metaContent("lean-reader-verification", "");
    state.verificationUrl = verUrl;
    var verPromise = verUrl
      ? loadVerificationRecord(verUrl).catch(function () { return null; })
      : Promise.resolve(null);
    Promise.all([loadJsonResource(corrUrl, "__LEAN_CORRESPONDENCE__"), verPromise])
      .then(function (results) {
        var corr = results[0];
        state.verification = results[1] && typeof results[1] === "object" ? results[1] : null;
        indexCorrespondence(corr);
        buildTopBar();
        attachPaperTriggers();
        applyHashFromLocation();
        window.addEventListener("hashchange", applyHashFromLocation);
        window.addEventListener("popstate", applyHashFromLocation);
        window.__LEAN_READER__ = {
          getState: function () {
            return {
              schema: state.corr ? state.corr.schema : null,
              viewMode: state.viewMode,
              activeId: state.activeId,
              activePassage: state.activePassage,
              activeDecl: state.activeDecl,
              activeTraceIdx: state.activeTraceIdx,
              navStackLength: state.navStack.length,
              originId: state.origin ? state.origin.id : null,
              itemCount: state.itemOrder.length,
              boundTriggers: Object.keys(state.triggersById).length,
              declTextsLoaded: state.declTexts !== null,
              proofTextsLoaded: state.proofTexts !== null,
              verificationLoaded: state.verification !== null,
              replay: replaySummary()
            };
          },
          openItem: function (id) {
            return openItem(id, { scrollToPaper: true, resetTrail: true, pushHistory: true });
          },
          openPassage: function (id) {
            return openPassage(id, { scrollToPaper: true, resetTrail: true, pushHistory: true });
          },
          openIndex: function () { openIndex(null, { pushHistory: true, query: "", tab: "items", filter: "all" }); },
          editions: function () { return availableEditions(); },
          lookup: function (query, filterMode) {
            openIndex(null, { pushHistory: true, query: query || "", tab: "items", filter: filterMode || "all" });
            var res = searchItems(state.indexQuery, state.indexFilter);
            return {
              collisionKind: res.collisionKind,
              total: res.hits.length,
              results: res.hits.slice(0, 20).map(function (h) {
                return {
                  id: h.item.id,
                  tier: h.tier,
                  label: itemLabel(h.item),
                  exactEditions: h.exactEditions,
                  matchedEditions: h.matchedEditions.map(function (m) {
                    return { edition: m.edition, name: editionName(m.edition), label: m.info.label, page: m.info.page };
                  })
                };
              })
            };
          },
          explained: function () {
            return state.itemOrder.map(function (id) { return state.itemsById[id]; }).filter(function (item) {
              return item.explanation && item.explanation.trace;
            }).map(function (item) {
              return { id: item.id, rows: item.explanation.trace.map(function (row) {
                return { fragments: (row.lean || []).length, declaration: row.declaration || mainDeclarationName(item) };
              }) };
            });
          },
          close: function () { closePanel({ pushHistory: true }); }
        };
      })
      .catch(function (err) {
        var meta = document.querySelector(".reading-meta");
        if (meta) {
          var notice = document.createElement("div");
          notice.className = "lr-bar";
          notice.textContent = "Lean correspondence data could not be loaded (" +
            (err && err.message ? err.message : "unknown error") + "). The complete paper remains readable below.";
          meta.insertAdjacentElement("afterend", notice);
        }
      });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
