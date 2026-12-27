From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_12 :
  stream registers cells_part768 boot = Some boot /\
  stream check cells_part768 (tree 78%uint63) = Some (tree 79%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
