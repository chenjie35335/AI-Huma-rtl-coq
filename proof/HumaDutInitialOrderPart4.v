From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_4 :
  stream registers cells_part256 boot = Some boot /\
  stream check cells_part256 (tree 70%uint63) = Some (tree 71%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
