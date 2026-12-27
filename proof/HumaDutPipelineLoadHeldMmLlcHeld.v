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
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutStqWrite HumaDutWalkNextBarePhase HumaDutPtwNextDrobStep.
Import StqWrite ArbBus.
Module PipelineLoadHeldMmLlcHeld.
Definition stage:=Cat (Wire 1 (Tap 268510 1 None 871 1247))
 (Cat (Cat (Cat (Wire 1 (Tap 268506 1 None 871 1243)) (Wire 2 (Tap 268507 2 None 871 1244)))
           (Cat (Wire 32 (Tap 268502 32 None 871 1239)) (Wire 8 (Tap 268508 8 None 871 1245))))
      (Cat (Cat (Wire 4 (Tap 268505 4 None 871 1242)) (Wire 1 (Tap 268503 1 None 871 1240)))
           (Cat (Wire 512 (Tap 268504 512 None 871 1241)) (Wire 64 (Tap 268509 64 None 871 1246))))).
Lemma cert:ArbBus.valid stage.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma pop d st (H:observed d st):
 (word st 268507=3 -> word st 268505=0) ->
 cut (word st 194537) 621 2=3 -> cut (word st 194537) 577 4=0.
Proof.
 intro I.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 194537 448 210 625 194536
   (RV.lit 625 0) (expr stage) _ 0 _ ltac:(vm_compute;reflexivity) ltac:(lia)
   (tap_bit _ _ H 194536 445 883 ltac:(vm_compute;auto)) ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])
   (ArbBus.evaluate d st stage H cert))) as X.
 rewrite X. destruct (flag st 194536);[discriminate|].
 pose proof (ArbBus.slice d st stage 621 2 (Some (Tap 268507 2 None 871 1244))
  H cert ltac:(lia) ltac:(lia) ltac:(change (621+2<=625);lia) ltac:(reflexivity)) as A.
 pose proof (ArbBus.slice d st stage 577 4 (Some (Tap 268505 4 None 871 1242))
  H cert ltac:(lia) ltac:(lia) ltac:(change (577+4<=625);lia) ltac:(reflexivity)) as B.
 rewrite A,B. exact I.
Qed.
End PipelineLoadHeldMmLlcHeld.

