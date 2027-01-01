include "graph/fzn_sub_digraph_match.mzn";
include "graph/fzn_sub_digraph_match_decomposed.mzn";

% the pattern nodes are index_set(match), the target nodes index_set(target_node_type); the rows
% of pattern are edges, whose index set is no node index, and a graph without edges has empty
% index sets
predicate sub_digraph_match(array[int,int] of int: target, array[int,int] of int: pattern,
			    array[int] of int: target_node_type, array[int] of int: pattern_node_type, array[int] of var int: match) =
    let { int: st2 = if length(target) = 0 then 2 else max(index_set_2of2(target)) - min(index_set_2of2(target)) + 1 endif,
          int: sp2 = if length(pattern) = 0 then 2 else max(index_set_2of2(pattern)) - min(index_set_2of2(pattern)) + 1 endif,
	  int: lm = if length(match) = 0 then 1 else min(index_set(match)) endif
	}
        in
        assert( st2 = 2 /\  sp2 = 2,
	    "graph_match: size of an edge must be 2 and min index of target, patter and match must be equal",
                if not (use_jacop_graph_constraints == false) then
                    fzn_sub_digraph_match(target, pattern, target_node_type, pattern_node_type, match, lm)
                else
                   fzn_sub_digraph_match_decomposed(target, pattern, target_node_type, pattern_node_type, match)
                endif
         );

% the target nodes are numbered from the first index of match, as the pattern nodes, up to the
% largest end of an edge of target
predicate sub_digraph_match(array[int,int] of int: target, array[int,int] of int: pattern, array[int] of var int: match) =
    let { int: lm = if length(match) = 0 then 1 else min(index_set(match)) endif,
          int: ut = if length(target) = 0 then lm - 1 else ub_array(target) endif
        } in
    sub_digraph_match(target, pattern,
                array1d(lm..ut, [1 | i in lm..ut]),
                array1d(index_set(match), [1 | i in index_set(match)]), match);
