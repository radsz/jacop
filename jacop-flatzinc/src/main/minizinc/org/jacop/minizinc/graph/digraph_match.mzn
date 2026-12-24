include "graph/fzn_digraph_match.mzn";
include "graph/fzn_digraph_match_decomposed.mzn";

% the target nodes are index_set(match) and index_set(target_node_type), the pattern nodes
% index_set(pattern_node_type); the rows of target and pattern are edges, whose index sets are no
% node indexes, and a graph without edges has empty index sets
predicate digraph_match(array[int,int] of int: target, array[int,int] of int: pattern,
			array[int] of int: target_node_type, array[int] of int: pattern_node_type, array[int] of var int: match) =
    let { int: st2 = if length(target) = 0 then 2 else max(index_set_2of2(target)) - min(index_set_2of2(target)) + 1 endif,
          int: sp2 = if length(pattern) = 0 then 2 else max(index_set_2of2(pattern)) - min(index_set_2of2(pattern)) + 1 endif,
	  int: lttype = if length(target_node_type) = 0 then 1 else min(index_set(target_node_type)) endif,
	  int: lptype = if length(pattern_node_type) = 0 then 1 else min(index_set(pattern_node_type)) endif,
	  int: lp = if length(match) = 0 then 1 else min(index_set(match)) endif
	}
        in
	  assert( st2 = 2 /\  sp2 = 2 /\ lp = lttype /\ lttype = lptype,
	    "graph_match: size of an edge must be 2 and mini index of target, patter and match must be equal",
                if not (use_jacop_graph_constraints == false) then
		  fzn_digraph_match(target, pattern, target_node_type, pattern_node_type, match, lp)
                else
		  fzn_digraph_match_decomposed(target, pattern, target_node_type, pattern_node_type, match)
                endif
	  );

% the nodes of target and pattern are index_set(match)
predicate digraph_match(array[int,int] of int: target, array[int,int] of int: pattern, array[int] of var int: match) =
    digraph_match(target, pattern,
                array1d(index_set(match), [1 | i in index_set(match)]),
                array1d(index_set(match), [1 | i in index_set(match)]), match);
