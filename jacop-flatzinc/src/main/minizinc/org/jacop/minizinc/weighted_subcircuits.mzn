% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
%-----------------------------------------------------------------------------%
% JaCoP predicate weighted_subcircuits (Vismara and Briot, CP 2018): up to
% length(tour_cost) disjoint circuits cover part of the nodes.
%   next[i]       the successor of node i, i itself when node i is left out;
%   tour[i]       the circuit of node i, 1..length(tour_cost), or 0 when left out;
%   tour_cost[k]  the sum of d[i, next[i]] over the nodes of circuit k;
%   cost          the sum of d[i, next[i]] over all nodes, so d[i, i] is the
%                 cost of leaving node i out.
% The nodes of each circuit form one circuit (or none), and the successors are
% all different.
%-----------------------------------------------------------------------------%
predicate weighted_subcircuits(array[int] of var int: next, array[int] of var int: tour,
                               array[int,int] of int: d, array[int] of var int: tour_cost,
                               var int: cost) =
  assert(index_set(tour) = index_set(next) /\ index_set_1of2(d) = index_set(next)
         /\ index_set_2of2(d) = index_set(next),
         "weighted_subcircuits: tour and d must be indexed by the nodes of next",
    % no node: every cost is a sum over no node (min(index_set(next)) would be undefined)
    if length(next) = 0 then
      cost = 0 /\ forall(k in index_set(tour_cost))(tour_cost[k] = 0)
    elseif length(tour_cost) = 0 then
      % no tour: every node is left out
      forall(i in index_set(next))(next[i] = i /\ tour[i] = 0)
      /\ cost = sum(i in index_set(next))(d[i, i])
    else
      % each node takes one cost of its row, and a tour some of them: bounds for costs declared
      % var int, without which the search cannot tell that it is complete
      cost in sum(i in index_set(next))(min(j in index_set(next))(d[i, j]))
           .. sum(i in index_set(next))(max(j in index_set(next))(d[i, j])) /\
      forall(k in index_set(tour_cost))(
        tour_cost[k] in sum(i in index_set(next))(min(0, min(j in index_set(next))(d[i, j])))
                     .. sum(i in index_set(next))(max(0, max(j in index_set(next))(d[i, j])))) /\
      jacop_weighted_subcircuits(next, tour, array1d(d), tour_cost, cost, min(index_set(next)))
    endif);

predicate jacop_weighted_subcircuits(array[int] of var int: next, array[int] of var int: tour,
                                     array[int] of int: d, array[int] of var int: tour_cost,
                                     var int: cost, int: offset);
