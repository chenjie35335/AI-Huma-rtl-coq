From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStqWrite.
From Huma Require Import HumaDutPipelineTap HumaDutPtabCredit HumaDutPtabCount.
Module PtabPipeline.
Import PtabCredit MatchTree MatchDecodeBus.
Definition payload0 := (Cat (Cat (Field 1 (Tap 168251 1 None 359 167))
     (Cat (Field 32 (Tap 168277 32 None 57 328))
     (Field 1 (Tap 161465 1 None 129 867))))
     (Cat (Cat (Field 8 (Tap 328721 8 None 268 550))
     (Field 32 (Tap 328722 32 None 503 650)))
     (Cat (Field 37 (Tap 328724 37 None 525 177))
     (Field 190 (Tap 329503 190 None 502 171))))).
Definition payload1 := (Cat (Cat (Cat (Field 1 (Tap 172921 1 None 343 688))
     (Field 32 (Tap 262135 32 None 867 325)))
     (Cat (Field 78 (Tap 277668 78 None 355 590))
     (Field 8 (Tap 262148 8 None 867 338))))
     (Cat (Cat (Cat (Cat (Field 11 (Tap 262147 11 None 867 337))
     (Field 11 (Tap 262146 11 None 867 336)))
     (Cat (Field 11 (Tap 262145 11 None 867 335))
     (Field 11 (Tap 262144 11 None 867 334))))
     (Cat (Cat (Field 11 (Tap 262143 11 None 867 333))
     (Field 11 (Tap 262142 11 None 867 332)))
     (Cat (Field 11 (Tap 262141 11 None 867 331))
     (Field 11 (Tap 262140 11 None 867 330)))))
     (Cat (Cat (Cat (Field 11 (Tap 262139 11 None 867 329))
     (Field 11 (Tap 262138 11 None 867 328)))
     (Cat (Field 11 (Tap 262137 11 None 867 327))
     (Field 11 (Tap 262136 11 None 867 326))))
     (Cat (Cat (Field 6 (Tap 262151 6 None 867 341))
     (Field 6 (Tap 262152 6 None 867 342)))
     (Cat (Field 6 (Tap 262149 6 None 867 339))
     (Field 32 (Tap 262150 32 None 867 340))))))).

Theorem capture init env s j : DutTrace.legal init env s (S j) ->
 r0 (fst(s (S j)))=(powered (env j) && flag (fst(s j)) 168251) /\
 r1 (fst(s (S j)))=(powered (env j) && flag (fst(s j)) 172921).
Proof.
 intro L. split.
 - refine (PipelineTap.sampled _ _ _ _ payload0 301 300 262162 867 352 277633 527 91 168251 359 167 L
     _ eq_refl ltac:(lia) ltac:(lia) eq_refl _ _ _);vm_compute;repeat constructor;discriminate.
 - refine (PipelineTap.sampled _ _ _ _ payload1 301 300 262258 867 448 277632 356 421 172921 343 688 L
     _ eq_refl ltac:(lia) ltac:(lia) eq_refl _ _ _);vm_compute;repeat constructor;discriminate.
Qed.
End PtabPipeline.
