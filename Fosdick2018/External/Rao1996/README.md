# Rao, Jana and Bandyopadhyay 1996

A. R. Rao, R. Jana, S. Bandyopadhyay, *A Markov chain Monte Carlo method for generating random (0,1)-matrices with given
marginals*, Sankhyā: The Indian Journal of Statistics, Series A 58 (1996), 225-242 (the paper's [rao1996markov]). The
paper cites with it D. J. Kleitman and D.-L. Wang, *Algorithms for constructing graphs and digraphs with given valences
and factors*, Discrete Mathematics 6 (1973), 79-88 (its [kleitman1973algorithms]), and M. D. LaMar, *Directed 3-cycle
anchored digraphs and their application in the uniform sampling of realizations from a fixed degree sequence*,
Proceedings of the Winter Simulation Conference (2011), 3353-3364 (its [lamar2011directed]).

- **Statement**, [`Directed.lean`](Directed.lean), `External.Rao1996.switching_reversal_connected`: any simple directed
  graph is transformed into any other with the same out-degrees and the same in-degrees by switchings and reversals of
  directed triangles. The vertices may form an infinite set; the arcs are finitely many.
- **Use in the paper**: Section 3.2, directed graphs, where the reversal of a directed triangle is added to the double
  edge swaps. `Fosdick2018.directed_triangle` shows that the double edge swaps alone are not enough.
- **Argument**: an argument of this formalization, by induction on the number of arcs that are in exactly one of the two
  graphs. These arcs, as entries of a 0-1 matrix whose rows are the tails and whose columns are the heads, contain a
  closed walk that goes from rows to columns by arcs of the first graph and from columns to rows by arcs of the second.
  Three consecutive arcs of the walk and the entry that completes their rectangle give a shorter closed walk, or a
  switching that brings the graphs closer, unless this entry is on the diagonal. When it always is, the walk closes
  after six steps, and these six are a directed triangle of the first graph and its reversal in the second. The sources were not consulted.
