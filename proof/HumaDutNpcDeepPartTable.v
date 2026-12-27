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
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
Module NpcDeepPartTable.
Import ReadZero NpcDeepPartWinner NpcDeepJointOther WbRobRest.
Definition pins p := (id (NpcNextOther.pulse p),option_map (fun c=>id (NpcNextOther.enable c)) (NpcNextOther.ctrl p)).
Definition ports := List.combine (rev (skipn 2 WbRob.mapping)) [57469;57480;57491;57502].
Definition routed n :=
 (map (fun p => (WbRobSelect.selector (fst (fst p)) (Z.of_nat n), Some (snd p))) ports ++
  map (fun u=>(id (change_en u), @None Z))
    (filter (fun u => id (filter_bits u) <? 89756) (suffix (WbRobEdge.entry n))))%list.
Lemma table :
 map (fun p=>map pins (retained p)) NpcNextLowTable.table = map routed (seq 0 128).
Proof. vm_compute;reflexivity. Qed.
Lemma int_lanes st : excludes st ->
 Forall (fun p=>blocks st (id (WbRob.completion (fst (fst p)))) (snd p)) ports.
Proof.
 intros (A&B&C&D). constructor;[exact A|]. constructor;[exact B|]. constructor;[exact C|].
 constructor;[exact D|constructor].
Qed.
Lemma assigned w l r k : In ((w,(l,r)),k) ports -> In (w,(l,r)) WbRob.mapping.
Proof.
 intro I. pose proof (in_combine_l _ _ _ _ I) as M.
 apply (proj2 (in_rev _ _)) in M.
 rewrite <- (firstn_skipn 2 WbRob.mapping). apply in_or_app. right. exact M.
Qed.
End NpcDeepPartTable.
