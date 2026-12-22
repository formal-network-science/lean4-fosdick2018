# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and for its
  publication.
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and the sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at commit
  `3350ed3`.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus 5.6)
  checked the statements, the proofs, the findings of the report and its account of the literature.

## First formalization (2026-12-22)

How it was made:

- The main session read the LaTeX source of the paper and the articles of Nishimura, wrote the inventory of the
  claims, and tested them by enumeration of the stub-labeled graphs with small degree sequences. This showed
  which claims in running text are false as printed.
- It wrote the definitions, the statements and the Challenge. Two sub-agents checked them against the LaTeX source
  before the proofs began.
- Sub-agents proved results in parallel: the theorems of Nishimura on loopy graphs; Taylor's theorem for connected graphs
  and the Havel-Hakimi algorithm; Figure 1, Section 4 and the adjacency matrices; stub matching, the asymptotic
  claims and assortativity; modularity and the other models. The main session proved the results of Section 2 and those
  of Section 3.2 for loopy graphs, integrated the parts and compared every statement with the checked one.
- Two sub-agents read the proofs against the LaTeX source. They found statements narrower than the text, and proofs of
  Lemma 2.15 and of the Havel-Hakimi algorithm that left the paper's or the source's argument. The main session
  rewrote these, and sub-agents proved the connectivity of the connected multigraphs and of the simple directed
  graphs, and further claims on the odds of nonsimple graphs and on modularity. Another sub-agent checked the
  statements and proofs that were added or changed.
- A sub-agent searched the literature for corrections of the paper and for earlier and later results on its questions.
- The main session ran the audit of the axioms, the route check, Comparator and the kernel checker con-ron, and
  wrote the documents. Independent sub-agents checked the findings of the report against the LaTeX source, and its
  account of the literature against the sources. After the first of these checks the main session proved Lemma 2.9 by
  the paper's own argument, the corrected claim on the flipper chain, and a further example of a space of loopy graphs that is not
  connected.

Figures, from the start, 2026-12-22 09:23 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
11:43 (UTC−08:00):

- Elapsed time: 2.4 h.
- Sub-agents: 17, at most 5 at once, with 3.3 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 579 | 0.90 M | 3.32 M | 87 M |
| Sub-agents | 951 | 1.17 M | 5.17 M | 82 M |

- Model calls: Claude Opus 5.6, 395 by the main session and 509 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what
came after that commit: these credits, the metadata of the submission and the last checks.
