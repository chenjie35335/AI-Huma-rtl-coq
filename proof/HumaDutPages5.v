From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutDecode.

Lemma pages_5_decode : forallb valid_page chunk5 = true.
Proof. vm_compute. reflexivity. Qed.
