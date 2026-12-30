/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.MaskPrice
import Masking.Explore.PINIConv.StrongCosts

namespace Masking.PINIConv

#guard [32,64].map (fun k =>
  [piniRecA2B 8 k, sparseRecA2B 8 k, strongSparseA2B 8 k, pairRecA2B 8 k, strongPairA2B 8 k,
    piniRecB2A 8 k].map fun c => (c.size,c.randCount)) ==
    [[(3735,660),(3723,660),(3779,688),(5240,440),(5296,468),(5097,947)],
     [(4471,792),(4459,792),(4515,820),(6288,528),(6344,556),(6091,1130)]]

end Masking.PINIConv
