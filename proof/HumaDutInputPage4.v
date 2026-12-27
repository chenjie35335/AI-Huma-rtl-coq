From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInputRange.
Lemma range_chunk4 : forallb (within_page internal_key) chunk4 = true.
Proof. vm_compute. reflexivity. Qed.
