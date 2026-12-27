From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInputRange.
Lemma range_chunk0 : forallb (within_page internal_key) chunk0 = true.
Proof. vm_compute. reflexivity. Qed.
