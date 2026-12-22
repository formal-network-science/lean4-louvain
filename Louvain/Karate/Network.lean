module

public import Louvain.Karate.Weights

/-! # The network of the Karate Club

The weights of `Louvain.Karate.Weights` are those of the graph of the club. -/

@[expose] public section

namespace Louvain

/-- The network of the Karate Club, with the weights of `karateBit`. -/
theorem ofSimpleGraph_karateGraph :
    ofSimpleGraph karateGraph = natNetwork karateBit karateBit_comm :=
  ofSimpleGraph_graphOfLinks karateBit_comm (by decide +kernel)

end Louvain
