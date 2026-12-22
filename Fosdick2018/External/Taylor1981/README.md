# Taylor 1981

R. Taylor, *Constrained switchings in graphs*, Combinatorial Mathematics VIII, Lecture Notes in Mathematics 884,
Springer, 1981, 314-336 (the paper's [taylor1981constrained]). D. Bienstock and O. Günlük, *A degree sequence problem
related to network design*, Networks 24 (1994), 195-205, is the paper's other citation for the same result
([bienstock1994degree]).

- **Simple graphs**, `External.Taylor1981.switching_connected`: any simple graph is transformed into any other with
  the same degrees by switchings. The theorem is that of
  [lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012), which this repository requires.
  **Use in the paper**: Lemma 2.11, for which the paper gives no proof.
- **Connected graphs**, [`Connected.lean`](Connected.lean), `External.Taylor1981.connected_switching_connected`: any
  connected simple graph is transformed into any other with the same degrees by switchings through connected graphs.
  **Use in the paper**: Section 3.2, the sampler of connected graphs.
- **Argument** for connected graphs: an argument of this formalization, by induction on the number of vertices. The
  neighbours of a vertex `u` of the smallest degree are changed one at a time, in one or the other of the two graphs, until
  they agree. A switching that first connects the graph without `u`, when it is not connected, makes this possible.
  The text of the sources was not consulted, only Taylor's abstract.
- **Connected multigraphs, with or without self-loops**: Taylor's abstract states the theorem for simple graphs,
  multigraphs and pseudographs. The last two are
  [`swapsWithin_connected_multigraph`](../../Section3/ConnectedMultigraphs.lean), by an argument of this formalization
  that uses Lemmas 2.4 and 2.10 of the paper.
