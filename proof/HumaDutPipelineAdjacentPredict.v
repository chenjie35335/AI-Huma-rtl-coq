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
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutNpcNextBru.
Module PipelineAdjacentPredict.
Import NpcNextBru.
Definition predicted st (l:bool):=flag st (if l then 236655 else 236626).
Definition destination st (l:bool):=word st (if l then 236654 else 236625).
Definition miss st (l:bool):=flag st (if l then 56574 else 56551).
Definition taken st (l:bool):=flag st (if l then 56569 else 56545).
Definition sequential st l:=(addr st l+if short st l then 2 else 4) mod 2^32.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma equal a b x y e pe ne :
  row_at cells pe ne = Some (eqn e (VExprBinOp VBinEq (node a) (node b))) ->
  holds d st a 32 x -> holds d st b 32 y -> B e (x =? y).
Proof.
  intros E [X A] [Y D]. unfold rd in A,D.
  apply (compute _ _ H _ _ _ _ _ _ E).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite A,D.
  change (value 1 (Z.land ((Z.b2z ((x mod 2^32) =? (y mod 2^32)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y);reflexivity.
Qed.
Lemma muxbit k p n c a b x y z :
  row_at cells p n=Some (eqn k (VExprCond (node c) (node a) (node b))) ->
  B c x -> B a y -> B b z -> B k (if x then y else z).
Proof.
  intros P X A Y. apply (compute _ _ H _ _ _ _ _ _ P).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in X,A,Y. rewrite X,A,Y. destruct x,y,z;reflexivity.
Qed.
Definition verdict l :=
 diag st l=(if taken st l then word st (if l then 56567 else 56543) else sequential st l) /\
 miss st l=(if taken st l then negb (predicted st l && (destination st l =? word st (if l then 56567 else 56543))) else predicted st l).
Lemma lane0: verdict false.
Proof.
 pose proof (get _ _ H 236634 32 849 662 ltac:(vm_compute;auto)) as C.
 pose proof (get _ _ H 56543 32 94 696 ltac:(vm_compute;auto)) as T.
 pose proof (LoadLogic.mux _ _ H 56538 8 835 32 236624 (RV.lit 32 2) (RV.lit 32 4) _ 2 4
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 236624 849 652 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as S.
 pose proof (Npc.add_ok _ _ H 56539 32 384 236634 56538 _ _ ltac:(vm_compute;reflexivity) C S) as P.
 pose proof (tap_bit _ _ H 56545 108 80 ltac:(vm_compute;auto)) as R.
 pose proof (LoadLogic.mux _ _ H 56546 114 768 32 56545 (node 56543) (node 56539) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T P) as D.
 split;[exact (UValue.pin_value _ _ H 56546 114 768 _ ltac:(vm_compute;auto) (proj2 D))|].
 pose proof (equal 236625 56543 _ _ 56547 104 606 ltac:(vm_compute;reflexivity) (get _ _ H 236625 32 849 653 ltac:(vm_compute;auto)) T) as E.
 pose proof (tap_bit _ _ H 236626 849 654 ltac:(vm_compute;auto)) as A.
 pose proof (CsrIrq.land _ _ H 56548 108 81 236626 56547 _ _ ltac:(vm_compute;reflexivity) A E) as Y.
 pose proof (Stq.neg _ _ H (Stq.Pin 56550 114 769) (node 56548) _ ltac:(vm_compute;reflexivity) Y) as Z0.
 exact (ReadRoute.bit_value _ _ _ _ (muxbit 56551 118 376 56545 56550 236626 _ _ _ ltac:(vm_compute;reflexivity) R Z0 A)).
Qed.
Lemma lane1: verdict true.
Proof.
 pose proof (get _ _ H 236663 32 849 691 ltac:(vm_compute;auto)) as C.
 pose proof (get _ _ H 56567 32 94 700 ltac:(vm_compute;auto)) as T.
 pose proof (LoadLogic.mux _ _ H 56562 8 850 32 236653 (RV.lit 32 2) (RV.lit 32 4) _ 2 4
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 236653 849 681 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as S.
 pose proof (Npc.add_ok _ _ H 56563 32 389 236663 56562 _ _ ltac:(vm_compute;reflexivity) C S) as P.
 pose proof (tap_bit _ _ H 56569 108 82 ltac:(vm_compute;auto)) as R.
 pose proof (LoadLogic.mux _ _ H 56570 114 770 32 56569 (node 56567) (node 56563) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T P) as D.
 split;[exact (UValue.pin_value _ _ H 56570 114 770 _ ltac:(vm_compute;auto) (proj2 D))|].
 pose proof (equal 236654 56567 _ _ 56571 104 609 ltac:(vm_compute;reflexivity) (get _ _ H 236654 32 849 682 ltac:(vm_compute;auto)) T) as E.
 pose proof (tap_bit _ _ H 236655 849 683 ltac:(vm_compute;auto)) as A.
 pose proof (CsrIrq.land _ _ H 56572 108 83 236655 56571 _ _ ltac:(vm_compute;reflexivity) A E) as Y.
 pose proof (Stq.neg _ _ H (Stq.Pin 56573 114 771) (node 56572) _ ltac:(vm_compute;reflexivity) Y) as Z0.
 exact (ReadRoute.bit_value _ _ _ _ (muxbit 56574 118 377 56569 56573 236655 _ _ _ ltac:(vm_compute;reflexivity) R Z0 A)).
Qed.
Lemma both l:verdict l.
Proof. destruct l;[exact lane1|exact lane0]. Qed.
Lemma correct l:miss st l=false ->
 diag st l=(if predicted st l then destination st l else sequential st l).
Proof.
 destruct (both l) as [D M]. rewrite M,D.
 destruct (taken st l);[|intros ->;reflexivity].
 rewrite negb_false_iff,andb_true_iff,Z.eqb_eq. intros [-> ->]. reflexivity.
Qed.
Lemma linear l:taken st l=false -> diag st l=sequential st l.
Proof. intro T. rewrite (proj1 (both l)),T. reflexivity. Qed.
End Run.
End PipelineAdjacentPredict.
