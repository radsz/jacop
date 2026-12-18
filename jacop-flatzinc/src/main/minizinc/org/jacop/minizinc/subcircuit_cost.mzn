% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
%-----------------------------------------------------------------------------%
% JaCoP predicate subcircuit_cost: x is a subcircuit (x[i] = i when node i is
% left out) and cost = sum(i in index_set(x))(d[i, x[i]]). The diagonal d[i, i]
% is the cost of leaving node i out, 0 when that costs nothing.
%
% JaCoP posts subcircuit with SubcircuitCost, which bounds the cost with the
% assignment problem and the Steiner cycle bound of Vismara and Briot (CP 2018).
% The same filtering is added automatically when a model states
% subcircuit(x) /\ cost = sum(i)(d[i, x[i]]); the predicate makes it explicit.
%-----------------------------------------------------------------------------%
predicate subcircuit_cost(array[int] of var int: x, array[int,int] of int: d, var int: cost) =
  assert(index_set_1of2(d) = index_set(x) /\ index_set_2of2(d) = index_set(x),
         "subcircuit_cost: d must be indexed by the nodes of x in both dimensions",
    % no node: the cost is the sum over no node (min(index_set(x)) would be undefined)
    if length(x) = 0 then
      cost = 0
    else
      let { int: l = min(index_set(x)) } in
      % each node takes one cost of its row: bounds for a cost declared var int, without which
      % the search cannot tell that it is complete
      cost in sum(i in index_set(x))(min(j in index_set(x))(d[i, j]))
           .. sum(i in index_set(x))(max(j in index_set(x))(d[i, j])) /\
      if l = 1 then
        jacop_subcircuit_cost(x, array1d(d), cost)
      else
        jacop_subcircuit_cost([x[i] - l + 1 | i in index_set(x)], array1d(d), cost)
      endif
    endif);

predicate jacop_subcircuit_cost(array[int] of var int: x, array[int] of int: d, var int: cost);
