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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneWinner HumaDutRobDonePacket
 HumaDutRobDoneCapacity HumaDutRobDoneOccupancy HumaDutRobDoneCursor HumaDutRobDoneHead
 HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutRobDoneRedirect HumaDutRobDoneAge HumaDutRobDoneExecute
 HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutPipelineAdjacentPredict HumaDutStqFastTypeQRing.
Module PipelineAdjacentRedirect.
Import RobRecover RobWinner RobRedirect RobAge PipelineAdjacentPredict StqFastTypeQRing.
Definition index st l:=Z.to_nat (NpcNextPacket.tag st l).
Definition stamp st (l:bool):=if l then RobAge.right st else RobAge.left st.
Definition inversion st l:=
 RobWinner.a st=true /\ RobWinner.b st=true /\
 before (stamp st l) (stamp st (negb l))=true /\
 age st (index st l)<age st (index st (negb l)).
Lemma valid d st l : observed d st -> RobExecute.candidate st l =
  (NpcNextPacket.issued st l && miss st l).
Proof.
 intro H. destruct l.
 - exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 53529 297 817 53166 56574 _ _
    ltac:(vm_compute;reflexivity) (tap_bit d st H 53166 296 114 ltac:(vm_compute;auto))
    (tap_bit d st H 56574 118 377 ltac:(vm_compute;auto)))).
 - exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 53518 297 811 53144 56551 _ _
    ltac:(vm_compute;reflexivity) (tap_bit d st H 53144 296 113 ltac:(vm_compute;auto))
    (tap_bit d st H 56551 118 376 ltac:(vm_compute;auto)))).
Qed.
Lemma defeat d st l : observed d st -> RobExecute.candidate st l=true ->
 age st (index st l)<age st (Z.to_nat (RobPacket.target st)) -> inversion st l.
Proof.
 intros H C. assert (F:b st || a st=true) by
  (apply orb_true_iff;destruct l;[left|right];exact C).
 pose proof (proj2 (arbitration _ _ H F)) as U.
 rewrite (RobPacket.payload _ _ H).
 destruct l.
 - change (b st=true) in C. unfold inversion,stamp,index. cbn [negb].
   change (age st (Z.to_nat (word st 236665)) < age st (Z.to_nat (Z.lor (if wa st then word st 236636 else 0) (if wb st then word st 236665 else 0))) ->
       a st=true /\ b st=true /\ before (RobAge.right st) (RobAge.left st)=true /\
       age st (Z.to_nat (word st 236665))<age st (Z.to_nat (word st 236636))).
   destruct (wb st) eqn:W.
   + destruct (wa st);[rewrite (U eq_refl eq_refl),Z.lor_diag|rewrite Z.lor_0_l];lia.
   + assert (A:wa st=true) by (pose proof (proj1 (arbitration _ _ H F));rewrite W,orb_false_r in H0;exact H0).
     rewrite A,Z.lor_0_r. intro D.
     assert (E:(word st 236665=?word st 236636)=false) by (apply Z.eqb_neq;intro E;rewrite E in D;lia).
     unfold wb in W. rewrite E,C,andb_false_r,orb_false_r,andb_true_l,negb_false_iff,andb_true_iff in W. tauto.
 - change (a st=true) in C. unfold inversion,stamp,index. cbn [negb].
   change (age st (Z.to_nat (word st 236636)) < age st (Z.to_nat (Z.lor (if wa st then word st 236636 else 0) (if wb st then word st 236665 else 0))) ->
       a st=true /\ b st=true /\ before (RobAge.left st) (RobAge.right st)=true /\
       age st (Z.to_nat (word st 236636))<age st (Z.to_nat (word st 236665))).
   destruct (wa st) eqn:W.
   + destruct (wb st);[rewrite <-(U eq_refl eq_refl),Z.lor_diag|rewrite Z.lor_0_r];lia.
   + assert (A:wb st=true) by (pose proof (proj1 (arbitration _ _ H F));rewrite W,orb_false_l in H0;exact H0).
     rewrite A,Z.lor_0_l. intro D.
     unfold wa in W. rewrite C,andb_true_l,negb_false_iff,andb_true_iff in W. tauto.
Qed.
Theorem registered init env s j l :
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 let st:=fst(s j) in let next:=fst(s(S j)) in
 flag st 89879=false -> RobExecute.candidate st l=true ->
 flag next 236994=true /\ redirect next=RobPacket.target st.
Proof.
 intros L R st next N C.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
 destruct (DutInput.at_edge _ _ _ _ K) as [g [G [A D]]].
 assert (Z:PhysicalGuard.read g st 2 true) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
 assert (V:candidates st=true).
 { unfold candidates. rewrite N,orb_true_iff. destruct l;[left|right];exact C. }
 split.
 - unfold flag. rewrite (RobCursor.capture f st next 236994 1 330702 849 1022 309 6 F U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
   pose proof (RobHead.g g st G 330702 309 6 1 (node 158907) 0 true (Z.b2z (candidates st))
    ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(lia)
    ltac:(destruct (candidates st);cbn;lia) (valid_d g st G)) as W.
   rewrite (proj1 (typed g st G 309 6 330702 1 ltac:(vm_compute;auto))),V in W.
   unfold word. rewrite W. reflexivity.
 - unfold redirect. rewrite (RobCursor.capture f st next 236996 7 330699 849 1024 325 110 F U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  destruct (good_tap g st G 7 (Tap 53551 83 (Some 44) 322 692)
    ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B P].
  pose proof (RobHead.g g st G 330699 325 110 7 (tap_expr 7 (Tap 53551 83 (Some 44) 322 692)) 0 true _
    ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(lia) B P) as Y.
  rewrite (proj1 (typed g st G 325 110 330699 7 ltac:(vm_compute;auto))) in Y.
  assert (E:word st 330699=RobPacket.target st) by (unfold word;rewrite Y;reflexivity).
  exact E.
Qed.
End PipelineAdjacentRedirect.
