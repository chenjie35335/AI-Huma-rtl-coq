From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutLoadAddress HumaDutStqWrite HumaDutCapture.
Import StqWrite.
Module PipelineLoadHeldMmLlcSlots.
Definition slots:=(join 184 139 (join 45 12 (join 33 32 (node 268515) (node 268511)) (join 12 4 (node 268514) (node 268513))) (join 139 59 (join 80 38 (join 42 40 (join 2 1 (node 268512) (node 268520)) (join 40 8 (node 268516) (node 268519))) (join 38 33 (join 5 1 (node 268518) (node 268517)) (join 33 32 (node 268525) (node 268521)))) (join 59 45 (join 14 2 (join 12 4 (node 268524) (node 268523)) (join 2 1 (node 268522) (node 268530))) (join 45 5 (join 40 8 (node 268526) (node 268529)) (join 5 1 (node 268528) (node 268527)))))).
Definition before (st:State):=(parts (parts (parts (word st 268515) (word st 268511) 1 32) (parts (word st 268514) (word st 268513) 8 4) 33 12) (parts (parts (parts (parts (word st 268512) (word st 268520) 1 1) (parts (word st 268516) (word st 268519) 32 8) 2 40) (parts (parts (word st 268518) (word st 268517) 4 1) (parts (word st 268525) (word st 268521) 1 32) 5 33) 42 38) (parts (parts (parts (word st 268524) (word st 268523) 8 4) (parts (word st 268522) (word st 268530) 1 1) 12 2) (parts (parts (word st 268526) (word st 268529) 32 8) (parts (word st 268528) (word st 268527) 4 1) 40 5) 14 45) 80 59) 45 139).
Lemma old d st (H:observed d st):good d st 184 slots (before st) /\
 (word st 268528=0 -> cut (before st) 1 4=0).
Proof.
 assert (W268515:atwidth (L 268515 871 1252) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268515:good d st 1 (node 268515) (word st 268515)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268515).
 assert (W268511:atwidth (L 268511 871 1248) 32) by (vm_compute;repeat constructor;discriminate).
 assert (G268511:good d st 32 (node 268511) (word st 268511)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268511).
 pose proof (LoadAddress.combine d st 1 32 _ _ _ _ ltac:(lia) ltac:(lia) G268515 G268511) as P1.
 assert (W268514:atwidth (L 268514 871 1251) 8) by (vm_compute;repeat constructor;discriminate).
 assert (G268514:good d st 8 (node 268514) (word st 268514)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268514).
 assert (W268513:atwidth (L 268513 871 1250) 4) by (vm_compute;repeat constructor;discriminate).
 assert (G268513:good d st 4 (node 268513) (word st 268513)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268513).
 pose proof (LoadAddress.combine d st 8 4 _ _ _ _ ltac:(lia) ltac:(lia) G268514 G268513) as P2.
 pose proof (LoadAddress.combine d st 33 12 _ _ _ _ ltac:(lia) ltac:(lia) P1 P2) as P3.
 assert (W268512:atwidth (L 268512 871 1249) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268512:good d st 1 (node 268512) (word st 268512)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268512).
 assert (W268520:atwidth (L 268520 871 1257) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268520:good d st 1 (node 268520) (word st 268520)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268520).
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G268512 G268520) as P4.
 assert (W268516:atwidth (L 268516 871 1253) 32) by (vm_compute;repeat constructor;discriminate).
 assert (G268516:good d st 32 (node 268516) (word st 268516)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268516).
 assert (W268519:atwidth (L 268519 871 1256) 8) by (vm_compute;repeat constructor;discriminate).
 assert (G268519:good d st 8 (node 268519) (word st 268519)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268519).
 pose proof (LoadAddress.combine d st 32 8 _ _ _ _ ltac:(lia) ltac:(lia) G268516 G268519) as P5.
 pose proof (LoadAddress.combine d st 2 40 _ _ _ _ ltac:(lia) ltac:(lia) P4 P5) as P6.
 assert (W268518:atwidth (L 268518 871 1255) 4) by (vm_compute;repeat constructor;discriminate).
 assert (G268518:good d st 4 (node 268518) (word st 268518)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268518).
 assert (W268517:atwidth (L 268517 871 1254) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268517:good d st 1 (node 268517) (word st 268517)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268517).
 pose proof (LoadAddress.combine d st 4 1 _ _ _ _ ltac:(lia) ltac:(lia) G268518 G268517) as P7.
 assert (W268525:atwidth (L 268525 871 1262) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268525:good d st 1 (node 268525) (word st 268525)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268525).
 assert (W268521:atwidth (L 268521 871 1258) 32) by (vm_compute;repeat constructor;discriminate).
 assert (G268521:good d st 32 (node 268521) (word st 268521)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268521).
 pose proof (LoadAddress.combine d st 1 32 _ _ _ _ ltac:(lia) ltac:(lia) G268525 G268521) as P8.
 pose proof (LoadAddress.combine d st 5 33 _ _ _ _ ltac:(lia) ltac:(lia) P7 P8) as P9.
 pose proof (LoadAddress.combine d st 42 38 _ _ _ _ ltac:(lia) ltac:(lia) P6 P9) as P10.
 assert (W268524:atwidth (L 268524 871 1261) 8) by (vm_compute;repeat constructor;discriminate).
 assert (G268524:good d st 8 (node 268524) (word st 268524)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268524).
 assert (W268523:atwidth (L 268523 871 1260) 4) by (vm_compute;repeat constructor;discriminate).
 assert (G268523:good d st 4 (node 268523) (word st 268523)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268523).
 pose proof (LoadAddress.combine d st 8 4 _ _ _ _ ltac:(lia) ltac:(lia) G268524 G268523) as P11.
 assert (W268522:atwidth (L 268522 871 1259) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268522:good d st 1 (node 268522) (word st 268522)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268522).
 assert (W268530:atwidth (L 268530 871 1267) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268530:good d st 1 (node 268530) (word st 268530)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268530).
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) G268522 G268530) as P12.
 pose proof (LoadAddress.combine d st 12 2 _ _ _ _ ltac:(lia) ltac:(lia) P11 P12) as P13.
 assert (W268526:atwidth (L 268526 871 1263) 32) by (vm_compute;repeat constructor;discriminate).
 assert (G268526:good d st 32 (node 268526) (word st 268526)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268526).
 assert (W268529:atwidth (L 268529 871 1266) 8) by (vm_compute;repeat constructor;discriminate).
 assert (G268529:good d st 8 (node 268529) (word st 268529)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268529).
 pose proof (LoadAddress.combine d st 32 8 _ _ _ _ ltac:(lia) ltac:(lia) G268526 G268529) as P14.
 assert (W268528:atwidth (L 268528 871 1265) 4) by (vm_compute;repeat constructor;discriminate).
 assert (G268528:good d st 4 (node 268528) (word st 268528)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268528).
 assert (W268527:atwidth (L 268527 871 1264) 1) by (vm_compute;repeat constructor;discriminate).
 assert (G268527:good d st 1 (node 268527) (word st 268527)) by exact (PhysicalPc.get _ _ H _ _ _ _ W268527).
 pose proof (LoadAddress.combine d st 4 1 _ _ _ _ ltac:(lia) ltac:(lia) G268528 G268527) as P15.
 pose proof (LoadAddress.combine d st 40 5 _ _ _ _ ltac:(lia) ltac:(lia) P14 P15) as P16.
 pose proof (LoadAddress.combine d st 14 45 _ _ _ _ ltac:(lia) ltac:(lia) P13 P16) as P17.
 pose proof (LoadAddress.combine d st 80 59 _ _ _ _ ltac:(lia) ltac:(lia) P10 P17) as P18.
 pose proof (LoadAddress.combine d st 45 139 _ _ _ _ ltac:(lia) ltac:(lia) P3 P18) as P19.
 split;[exact P19|].
 intro F. unfold before. rewrite F.
 repeat (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]);reflexivity.
Qed.
End PipelineLoadHeldMmLlcSlots.
