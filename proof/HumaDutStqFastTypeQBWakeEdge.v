From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf
 HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutLoadCore HumaDutReadRoute
 HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutStqFastTypeQBWakePins HumaDutStqFastTypeQBWakeSelect.
Import Bus StqFastTypeQBWakePins.
Module StqFastTypeQBWakeEdge.
Definition waiting st i:=flag st (id (latched (line i))).
Definition incoming st i:=flag st (id (birth (line i))).
Definition picked st i:=flag st (id (wake (line i))).
Lemma state d st i : observed d st -> (i<16)%nat ->
 let p:=line i in
 PhysicalGuard.read d st (id (blocked p)) (waiting st i || flag st (id (cancel p))).
Proof.
 intros H I p.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 16 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[[[[[[[C Y] F] R] X] A] O] W] B] D].
 pose proof (StqFastTypeQBDFf.save _ _ _ F) as G.
 assert (E:atwidth (latched p) 1) by (unfold atwidth,located,p;rewrite G;split;reflexivity).
 exact (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ B)
    (tap_bit _ _ H _ _ _ E) (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C))).
Qed.
Lemma issued d st l i : observed d st -> (l<3)%nat -> (i<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdIssue.ports l) i -> waiting st i=false.
Proof.
 intros H L0 I R0.
 pose proof (StqFastTypeQBWakeSelect.open2 _ _ _ H I (StqFastTypeQBWakeSelect.active _ _ _ _ H L0 I R0)) as Y.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 16 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. apply andb_true_iff in T as [_ D].
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H _ _ _ _ _
    (StqFastTypeQBDMask.drives_ok _ _ _ _ D) (state _ _ _ H I))),negb_true_iff,orb_false_iff in Y.
 exact (proj1 Y).
Qed.
Theorem edge init env s j i :
 DutTrace.legal init env s (S j) -> (i<16)%nat ->
 MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in waiting (fst(s(S j))) i =
 if StqFastTypeQBStdEdge.update st i then incoming st i
 else (waiting st i || flag st (id (cancel (line i)))) && negb (picked st i).
Proof.
 intros L I R st.
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G D]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]].
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 16 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[[[[[[[C Y] F] J] X] A] O] W] B] _].
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ W))) as U.
 assert (Inv:PhysicalGuard.read d st (id (off (line i))) (negb (picked st i))).
 { apply (compute _ _ H _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ O)).
   unfold neg,ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U.
   rewrite U. unfold picked,st. destruct (flag _ _);reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ A)
    (state _ _ _ H I) Inv) as M.
 set (e:=(waiting st i || flag st (id (cancel (line i)))) && negb (picked st i)) in *.
 assert (bb:forall b,0<=Z.b2z b<2^1) by (destruct b;cbn;lia).
 pose proof (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ (Z.b2z (incoming st i)) (Z.b2z e)
  (StqFastTypeQBDFf.mux _ _ _ _ _ X) ltac:(lia)
  (tap_bit _ _ H _ _ _ (proj1 (StqFastTypeQBStdWire.wires _ I)))
  (conj (bb (incoming st i)) (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ Y)))
  (conj (bb e) M)) as [V E].
 pose proof (StqFastTypeQBDFf.mux _ _ _ _ _ J) as D0.
 pose proof (RobHead.g _ _ H _ _ _ 1 _ _ _ _ D0 ltac:(lia) P ltac:(lia) V E) as Z.
 pose proof (RobCursor.capture _ _ _ _ _ _ _ _ _ _ G D (StqFastTypeQBDFf.save _ _ _ F) (width_of _ _ _ D0) ltac:(lia)) as Q.
 unfold waiting at 1. unfold flag at 1. rewrite Q. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ Z),R.
 change (((if StqFastTypeQBStdEdge.update st i then Z.b2z (incoming st i) else Z.b2z e)=?1)=(if StqFastTypeQBStdEdge.update st i then incoming st i else e)).
 destruct (StqFastTypeQBStdEdge.update st i), (incoming st i), e; reflexivity.
Qed.
End StqFastTypeQBWakeEdge.
