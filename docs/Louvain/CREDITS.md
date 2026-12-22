# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and for its
  publication.
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and the sub-agents, in one session. The sub-agents that
  read web pages also used Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements, the proofs and the report's findings against the published paper, and its
  account of the literature against the sources.

## First formalization (2026-12-21)

How it was made:

- The main session read the published paper and the LaTeX source on arXiv, wrote the inventory of the
  claims, the definitions and the statements, and proved them, starting with the general theory, then
  the ring of cliques and the Karate Club.
- It tested the claims by computation: the passes on the ring in random orders, which showed that the
  second pass depends on the order, the Karate Club with 77 and 78 links, and small networks with
  self-loops.
- An independent sub-agent checked the statements against the paper. It asked for the example of Figure
  1, a sharper statement on the order of the nodes, and corrections of docstrings. The main session
  applied them, and proved the passes of Figure 1 and the example with two orders.
- The main session ran the audit of the axioms, the route check, Comparator and the kernel checker
  con-ron, and wrote the documents.
- One independent sub-agent checked the new statements, the proofs and the report against the paper,
  another the account of the literature against the sources, and two read web pages. The first found
  that the theorem on the Karate Club covered one run where the report spoke of every breaking rule,
  and that the example of a network with self-loops was not one that the algorithm builds. The main
  session strengthened the theorem, replaced the example by one that the algorithm reaches, corrected
  the documents, and ran the checks again.

Figures, from the start, 2026-12-21 22:28 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-21 23:33 (UTC−08:00), from the session transcript:

- elapsed time: 1.09 h;
- sub-agents: 5, at most 2 running at once, 0.4 h of work in all;
- sub-agents: 127 tool calls; tokens: 0.12M output, 0.79M input, 6M cache reads;
- main session: 208 tool calls; tokens: 0.35M output, 1.10M input, 28M cache reads;
- model calls: `claude-opus-5-6`, 128 by the main session and 46 by the sub-agents;
  `claude-haiku-5-5`, 4 by the sub-agents.
