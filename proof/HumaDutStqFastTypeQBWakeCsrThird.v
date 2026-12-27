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

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus
 HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutNpcDeepLdIqWakePins.
From Huma Require Import HumaDutGprIqStage.
Import Bus NpcDeepLdIqWakePins.
From Huma Require Import HumaDutWbRobMask HumaDutGprPermitPins HumaDutStqFastTypeQBWakePort HumaDutStqFastTypeQBWakeCsrReady HumaDutPc.
Module StqFastTypeQBWakeCsrThird.
Import WbRobMask StqFastTypeQBDFf StqFastTypeQBDMask.
Definition third := NpcDeepLdIqWakePins.R (pt 237031 849 1059) (pt 17282 21 84) (pt 17283 68 518) (pt 360000 777 371)
 (pt 17303 776 18) (pt 17299 775 425) (pt 17302 532 115) (pt 17301 527 278) (pt 17300 525 360).
Definition physical:=pt 237025 849 1053.
Definition check f := let p:=third in
 GprPermitFast.shape_b f (cancel p) 1 && GprPermitFast.shape_b f (birth p) 1 &&
 ff_b f (latched p) (rst p) &&
 wired f (rst p) (node 2) (op (choice p)) (RV.lit 1 0) &&
 wired f (choice p) (op (NpcDeepLdIqWakePins.we O)) (op (birth p)) (op (stay p)) &&
 drives_b f (stay p) 1 (VExprBinOp VBinBAnd (op (blocked p)) (op (off p))) &&
 drives_b f (off p) 1 (neg (op (wake p))) &&
 drives_b f (wake p) 1 (access (op physical)) &&
 drives_b f (blocked p) 1 (VExprBinOp VBinLOr (op (latched p)) (op (cancel p))) &&
 drives_b f (pt 17319 103 178) 1 (VExprUniOp VUniNot (op (blocked p))).

Lemma certificate : check (cache NpcDeepLdIqWakePins.pages)=true.
Proof. vm_compute;reflexivity. Qed.
Definition waiting st:=flag st (id (latched third)).
Definition picked st:=flag st 17300.
Definition incoming st:=flag st 17299.
Lemma bus d st : observed d st -> picked st=Z.testbit (word st 14319) (word st 237025).
Proof. intros H. exact (StqFastTypeQBWakePort.read _ _ _ (pt 17300 525 360) _ H ltac:(vm_compute;reflexivity)
  (PhysicalPc.get _ _ H 237025 7 849 1053 ltac:(vm_compute;auto))). Qed.
Theorem edge init env s j :
 DutTrace.legal init env s (S j) -> 
 MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in waiting (fst(s(S j))) =
 if GprIqStage.active st O then incoming st
 else waiting st && negb (picked st).
Proof.
 intros L R st. assert (I:(O<64)%nat) by lia.
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G D]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]].
 pose proof (certificate) as T.
 unfold check in T. cbv zeta in T. apply andb_true_iff in T as [T _].
 apply andb_true_iff in T as [T B].
 apply andb_true_iff in T as [T W].
 apply andb_true_iff in T as [T Inv0].
 apply andb_true_iff in T as [T A].
 apply andb_true_iff in T as [T X].
 apply andb_true_iff in T as [T J].
 apply andb_true_iff in T as [T F].
 apply andb_true_iff in T as [C Y].
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ W))) as U.
 assert (Inv:PhysicalGuard.read d st (id (off third)) (negb (picked st))).
 { apply (compute _ _ H _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ Inv0)).
   unfold neg,ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U.
   rewrite U. unfold picked,st. destruct (flag _ _);reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ A)
    (StqFastTypeQBWakeCsrReady.operand3 H) Inv) as M.
 set (e:=waiting st && negb (picked st)) in *.
 assert (bb:forall b,0<=Z.b2z b<2^1) by (intro a;destruct a;cbn;lia).
 pose proof (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ _ (Z.b2z (incoming st)) (Z.b2z e)
  (StqFastTypeQBDFf.mux _ _ _ _ _ X) ltac:(lia)
  (tap_bit _ _ H _ _ _ (proj1 (GprIqStage.verified _ I)))
  (conj (bb (flag st (id (birth third)))) (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ Y)))
  (conj (bb e) M)) as [V E].
 pose proof (StqFastTypeQBDFf.mux _ _ _ _ _ J) as D0.
 pose proof (RobHead.g _ _ H _ _ _ 1 _ _ _ _ D0 ltac:(lia) P ltac:(lia) V E) as Z.
 pose proof (RobCursor.capture _ _ _ _ _ _ _ _ _ _ G D (StqFastTypeQBDFf.save _ _ _ F) (width_of _ _ _ D0) ltac:(lia)) as Q.
 unfold waiting at 1. unfold flag at 1. rewrite Q. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ Z),R.
 change (((if GprIqStage.active st O then Z.b2z (incoming st) else Z.b2z e)=?1)=(if GprIqStage.active st O then incoming st else e)).
 destruct (GprIqStage.active st O), (incoming st), e; reflexivity.
Qed.
End StqFastTypeQBWakeCsrThird.
