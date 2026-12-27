From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineVpnSource HumaDutPipelineVpnRefill.
From Huma Require Import HumaDutPtwNextTags.
Module PipelineFetchVpnEdge.
Import StqWrite.
Lemma value_mux d st k w p n a b c x y z :
 observed d st ->
 row_at cells p n = Some (assignment k w (VExprCond (node a) b c)) ->
 0<w -> PhysicalGuard.read d st a x -> good d st w b y -> good d st w c z ->
 word st k=if x then y else z.
Proof.
 intros H T W X Y Z0.
 destruct (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ T W X Y Z0) as [_ A].
 change (rd d st k = value w (if x then y else z)) in A.
 rewrite (read_eq _ _ k (proj1 (lookup _ _ H _ _ _ T))) in A.
 unfold word at 1. rewrite A. reflexivity.
Qed.
Definition payload st:=cut (word st 329872) 62 60.
Lemma edge start env snaps j :
 DutTrace.legal start env snaps (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 let st:=fst(snaps j) in let after:=fst(snaps (S j)) in
 flag st 160117=false ->
 word after 262132=cut (payload st) 38 20 /\
 word after 262126=cut (payload st) 59 1 /\
 word after 262129=cut (payload st) 58 1 /\
 word after 271567=(if flag st 177429 then cut (payload st) 38 20 else word st 271567).
Proof.
 intros L E st after C.
 destruct (PrfEdge.running _ _ _ _ L E) as (d&a&H&U&R&J&D).
 fold st after in H,U,R,J,D.
 assert (Z0:good d st 60 (RV.lit 60 0) 0) by (split;[cbn;lia|reflexivity]).
 assert (B:PhysicalGuard.read d st 2 true) by exact R.
 pose proof (value_mux _ _ 329706 60 400 37 2 (node 160115) (RV.lit 60 0) _ _ _ H
   ltac:(vm_compute;reflexivity) ltac:(lia) B
   (PhysicalPc.get _ _ H 160115 60 394 1 ltac:(vm_compute;auto)) Z0) as A.
 pose proof (value_mux _ _ 160115 60 394 1 160117 (RV.lit 60 0) (tap_expr 60 (Tap 329872 122 (Some 62) 391 751)) _ _ _ H
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 160117 57 320 ltac:(vm_compute;auto)) Z0
   (good_tap _ _ H 60 (Tap 329872 122 (Some 62) 391 751) ltac:(lia) ltac:(certify_ff))) as Q.
 rewrite C in Q. change (word st 329706=word st 160115) in A.
 rewrite Q in A. change (word st 329706=payload st) in A.
 split.
 { pose proof (Capture.capture _ _ _ J D 20 (Tap 262132 20 None 867 322) (Tap 329706 60 (Some 38) 400 37) ltac:(certify_ff)) as V.
   change (word after 262132=cut (word st 329706) 38 20) in V. now rewrite V,A. }
 split.
 { pose proof (Capture.capture _ _ _ J D 1 (Tap 262126 1 None 867 316) (Tap 329706 60 (Some 59) 400 37) ltac:(certify_ff)) as V.
   change (word after 262126=cut (word st 329706) 59 1) in V. now rewrite V,A. }
 split.
 { pose proof (Capture.capture _ _ _ J D 1 (Tap 262129 1 None 867 319) (Tap 329706 60 (Some 58) 400 37) ltac:(certify_ff)) as V.
   change (word after 262129=cut (word st 329706) 58 1) in V. now rewrite V,A. }
 pose proof (PtwTags.write_bank _ _ _ _ _ L (proj1 (PtwTags.cert true))) as V.
 change (word after 271567=if flag (env j) reset_n_id then word st 177431 else 0) in V.
 assert (En:flag (env j) reset_n_id=true) by (unfold flag,word;rewrite (proj2 E);reflexivity).
 rewrite V,En. unfold payload. rewrite WalkPhase.nested by lia.
 exact (value_mux _ _ 177431 20 400 31 177429 (tap_expr 20 (Tap 329872 122 (Some 100) 391 751)) (node 271567) _ _ _ H
   ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 177429 393 172 ltac:(vm_compute;auto))
   (good_tap _ _ H 20 (Tap 329872 122 (Some 100) 391 751) ltac:(lia) ltac:(certify_ff))
   (PhysicalPc.get _ _ H 271567 20 874 315 ltac:(vm_compute;auto))).
Qed.
End PipelineFetchVpnEdge.
