include "graph/fzn_clique.mzn";
include "graph/fzn_clique_decomposed.mzn";

% the nodes are index_set(c); the rows of graph are its edges, so their index set is no node index
predicate clique(array[int,int] of int: graph, array[int] of var bool: c) =
     let { int: lc = if length(c) = 0 then 1 else min(index_set(c)) endif
         } in
         if not (use_jacop_graph_constraints == false) then
           fzn_clique(graph, c, lc)
         else
           fzn_clique_decomposed(graph, c)
         endif;
