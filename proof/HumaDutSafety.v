From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutUpstream HumaDutChecker HumaDutSlots HumaDutPriority
  HumaDutMemoryValid HumaDutFlushValid.
Module Safety.
Definition at_port st n := DutTrace.guarded st (nth n assert_ports (0,0)).
(* Adapter checks left after the flush-mask and lane-valid proofs. *)
Definition pending n :=
  (n = 71 \/ 73 <= n < 114 \/ exists u, u < 16 /\ n = 115 + 2*u)%nat.
Definition diagnostics st := forall n, pending n -> at_port st n.
Definition pendingb n :=
  ((n =? 71) || ((73 <=? n) && (n <? 114)) ||
    ((115 <=? n) && (n <? 146) && Nat.odd n))%nat.
Lemma pending_spec n : pendingb n = true <-> pending n.
Proof.
  unfold pendingb,pending. rewrite !orb_true_iff,!andb_true_iff,Nat.eqb_eq,
    !Nat.leb_le,!Nat.ltb_lt,Nat.odd_spec. unfold Nat.Odd.
  split.
  - intros [[A|A]|[[A B] [m M]]];[lia|lia|].
    right. right. exists (m-57)%nat. lia.
  - intros [A|[A|[u [U E]]]];[lia|lia|].
    right. split;[lia|]. exists (57+u)%nat. lia.
Qed.
Lemma count : List.length (filter pendingb (seq 0 146)) = 58%nat.
Proof. vm_compute;reflexivity. Qed.
Lemma checker_part : firstn 71 assert_ports = List.concat checker_ports.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_nth {A} n m (xs:list A) d : (n<m)%nat ->
  nth n (firstn m xs) d = nth n xs d.
Proof.
  revert m xs. induction n;intros [|m] [|a l] B;try lia;try reflexivity.
  cbn. apply IHn;lia.
Qed.
Lemma split_ports start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  DutTrace.safe st <-> PhysicalChecker.checked st /\ diagnostics st.
Proof.
  intros L st. unfold DutTrace.safe,PhysicalChecker.checked. rewrite <- checker_part.
  split.
  - intro A. split.
    + rewrite <- (firstn_skipn 71 assert_ports) in A. now apply Forall_app in A as [A _].
    + intros n N. apply (proj1 (Forall_forall _ _) A). apply nth_In.
      change (n<146)%nat. unfold pending in N. destruct N as [N|[N|[u [U E]]]];lia.
  - intros [C D]. apply Forall_forall. intros p P. apply In_nth with (d:=(0,0)) in P as [n [N E]].
    subst p. change (n<146)%nat in N. destruct (lt_dec n 71) as [B|B].
    + apply (proj1 (Forall_forall _ _) C).
      rewrite <- (prefix_nth _ _ _ _ B). apply nth_In. rewrite length_firstn. change (n < Nat.min 71 146)%nat. lia.
    + destruct (Nat.eq_dec n 72) as [->|F];[exact (FlushValid.on_trace _ _ _ _ L)|].
      destruct (lt_dec n 114) as [Q|Q];[apply D;unfold pending;lia|].
      pose proof (Nat.div_mod (n-114) 2 ltac:(lia)) as Div.
      pose proof (Nat.mod_upper_bound (n-114) 2 ltac:(lia)) as Bound.
      set (u := ((n-114)/2)%nat). assert (U : (u<16)%nat) by (unfold u;lia).
      assert (A : (n=114+2*u \/ n=115+2*u)%nat) by (unfold u;lia).
      destruct A as [A|A].
      * rewrite A. exact (MemoryValid.on_trace _ _ _ _ L u U).
      * apply D. right. right. now exists u.
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (forall j, S j = k ->
    let prev := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) prev i -> Upstream.contract snapshots j i) ->
  (DutTrace.safe (fst (snapshots k)) <-> diagnostics (fst (snapshots k))).
Proof.
  intros L Q. rewrite (split_ports _ _ _ _ L). split; [intros [_ D];exact D|].
  intro D. exact (conj (Upstream.on_trace _ _ _ _ L Q) D).
Qed.
End Safety.
