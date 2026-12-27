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
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncFinal HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge
 HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmFlag HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutReclaim HumaDutExLoadBits
 HumaDutNpcDeepLdMmio HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow.
Module PipelineLoadHeldMmPriority.
Import ExLoadBits StqFastTypeScPrefix StqFastTypeScGrow NpcDeepLdMmio.
Definition moved:=(ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 155034 358 120)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 154628 358 119))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 154229 358 118)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 153820 358 117)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 153419 358 116)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 153018 358 115))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 152622 358 114)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 152210 358 113))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 151775 358 112)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 151352 358 111))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 150965 358 110)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 150567 358 109)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 150181 358 108)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 149775 358 107))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 149338 358 106)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 148905 358 105)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 148523 358 104)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 148124 358 103))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 147739 358 102)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 147339 358 101)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 146904 358 100)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 146467 358 99))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 146081 358 98)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 145680 358 97))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 145302 358 96)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 144896 358 95))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 144462 358 94)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 144026 358 93)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 143638 358 92)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 143237 358 91))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 142850 358 90)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 142457 358 89))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 142028 358 88)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 141590 358 87))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 141189 358 86)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 140795 358 85)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 140399 358 84)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 140004 358 83))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 139590 358 82)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 139156 358 81))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 138738 358 80)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 138349 358 79))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 137950 358 78)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 137564 358 77)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 137156 358 76)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 136720 358 75))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 136288 358 74)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 135907 358 73)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 135507 358 72)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 135120 358 71))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 134721 358 70)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 134285 358 69)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 133849 358 68)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 133463 358 67))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 133065 358 66)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 132687 358 65))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 132311 358 64)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 131894 358 63))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 131492 358 62)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 131093 358 61)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 130679 358 60)))
 (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 130265 358 59))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdMmio.whole (L 129850 358 58)))
 (ArbBus.Zero 1))))))).
Lemma ready:ArbBus.valid moved.
Proof. apply (NpcBankCheck.bus_ok (map (fun n=>Nat.eqb n 358) (seq 0 359))). vm_compute;reflexivity. Qed.
Lemma mapped:fold_right (fun n R=>let i:=Z.of_nat n in
 ArbBus.field moved (i+1) 1=ArbBus.field NpcDeepLdMmio.bank i 1 /\ R) True (seq 0 63).
Proof. vm_compute;repeat constructor. Qed.
Lemma pair i:0<=i<63 ->
 ArbBus.field moved (i+1) 1=ArbBus.field NpcDeepLdMmio.bank i 1.
Proof.
 intro I. replace i with (Z.of_nat (Z.to_nat i)) by lia.
 assert (T:In (Z.to_nat i) (seq 0 63)) by (apply in_seq;lia).
 pose proof mapped as U. revert T U. generalize (seq 0 63). induction l as [|n l IH].
 - contradiction.
 - intros [E|T] [A B];[now rewrite <-E|exact (IH T B)].
Qed.
Definition req st:=ArbBus.val st NpcDeepLdMmio.bank.
Lemma bit0 x y:StqWrite.cut x 0 1=ArbBus.read y 1 None -> Z.testbit x 0=false.
Proof. intro Z0. unfold StqWrite.cut in Z0. rewrite <- Reclaim.extract by lia. rewrite Z0. reflexivity. Qed.
Lemma bitp x y z i:0<i -> StqWrite.cut x i 1=z -> StqWrite.cut y (i-1) 1=z ->
 (Z.testbit x i=true <-> 0<i /\ Z.testbit y (i-1)=true).
Proof. intros I X Y. unfold StqWrite.cut in X,Y. rewrite <- !Reclaim.extract by lia. rewrite X,Y. intuition. Qed.
Lemma shift d st (H:observed d st) i (I:0<=i<64):Z.testbit (ArbBus.val st moved) i=true <-> 0<i /\ Z.testbit (req st) (i-1)=true.
Proof. destruct (Z.eq_dec i 0) as [->|N].
   - assert (Z1:ArbBus.field moved 0 1=Some None) by (vm_compute;reflexivity).
     pose proof (ArbBus.slice _ _ _ 0 1 None H ready ltac:(lia) ltac:(lia) ltac:(change (0+1<=64);lia) Z1) as Z0.
     rewrite (bit0 _ _ Z0). split;[discriminate|intros;lia].
   - pose proof (pair (i-1) ltac:(lia)) as P. replace (i-1+1) with i in P by lia.
     assert (B:exists t,ArbBus.field NpcDeepLdMmio.bank (i-1) 1=Some t).
     { pose proof (NpcDeepLdWires.verified (i-1) ltac:(lia)) as V.
       unfold NpcDeepLdWires.check in V.
       do 2 (apply andb_prop in V as [V _]).
       apply andb_prop in V as [_ V]. apply andb_prop in V as [V _].
       apply andb_prop in V as [_ V]. apply andb_prop in V as [V _].
       eexists. exact (NpcDeepLdWires.field _ _ V). }
     destruct B as [t B]. rewrite B in P.
     pose proof (ArbBus.slice _ _ _ i 1 _ H ready ltac:(lia) ltac:(lia) ltac:(change (i+1<=64);lia) P) as Y.
     pose proof (ArbBus.slice _ _ _ (i-1) 1 _ H valid ltac:(lia) ltac:(lia) ltac:(rewrite width;lia) B) as X.
     exact (bitp _ _ _ i ltac:(lia) Y X).
Qed.
Lemma stage_one d st (H:observed d st):span (req st) 2 (word st 129061).
Proof.
 assert (D:drives (L 129061 359 82) 64 (either (ArbBus.expr NpcDeepLdMmio.bank) (ArbBus.expr moved))) by (abstract (vm_compute;reflexivity)).
 pose proof (ArbBus.evaluate _ _ _ H ready) as R.
 pose proof (ArbBus.evaluate _ _ _ H valid) as T.
 rewrite width in T. replace (ArbBus.width moved) with 64 in R by reflexivity.
 intros i I. pose proof (drive _ _ H _ 64 _ _ ltac:(lia) D
  (disjunction _ _ _ _ _ _ _ (from_good _ _ _ _ _ T) (from_good _ _ _ _ _ R)) i I) as Val. unfold test in Val;cbv [id] in Val;rewrite Val.
 rewrite orb_true_iff.
 rewrite (shift _ _ H i I). unfold req.

 split.
 - intros [V|[A V]];[exists i|exists (i-1)];repeat split;try assumption;lia.
 - intros [k [K [B V]]]. destruct (Z.eq_dec k i) as [->|N];[left;exact V|].
   right. replace k with (i-1) in V by lia. split;[lia|exact V].
Qed.
End PipelineLoadHeldMmPriority.
