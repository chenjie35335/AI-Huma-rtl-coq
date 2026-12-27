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
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutArbKill HumaDutExLoadBits HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdIqRpKill HumaDutCsrIrq HumaDutReadRoute.
Module PipelineLoadHeldMmDead.
Local Opaque NpcDeepLdGate.route NpcDeepLdCutPins.route.
Import ReadZero NpcDeepLdGate NpcDeepLdCutPins NpcDeepLdCut.
Lemma dead d st q (H:observed d st):0<=q<64 -> NpcDeepLdState.busy st q=true -> LdOwnerUpdate.allocated st q=false ->
 NpcDeepLdFlush.killed st q=true -> flag st 89879=true \/
 flag st 236994=true /\ flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=true.
Proof.
 intros Q B A Y0.
 destruct (NpcDeepLdCutPins.valid q Q) as (U&V&W&Y&J&D&E&G&K&M&C&_&_&_&R&_).
 destruct (NpcDeepLdGate.valid _ Q) as (_&T&_&Hc&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 pose proof (blocked _ _ H _ _ _ _ _ _ R (width_of _ _ _ U) V W Y J) as Z0.
 pose proof (blocked _ _ H _ _ _ _ _ _ (width_of _ _ _ C) (width_of _ _ _ D) E G K M) as Z1.
 unfold NpcDeepLdState.busy in B.
 rewrite (disj4 _ _ H _ _ Hc U),T,B in Z0.
 rewrite (choose_value d st H q _ _ Q R C),A in Z1.
 destruct (NpcDeepLdFlush.alive_reset _ _ H _ Q) as (O&L&N).
 rewrite L,Z1 in Y0. destruct (flag st 89879) eqn:G1;[left;reflexivity|right].
 destruct (flag st 236994) eqn:F;[split;[reflexivity|]|discriminate Y0].
 rewrite orb_false_l in Y0. pose proof (proj2 (andb_prop _ _ Y0)) as X.
 destruct (NpcDeepLdGate.valid q Q) as (_&_&_&_&_&B0&_&_&_&_&_&_&_&D0&_).
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X0.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D0 X0 (tap_bit _ _ H _ _ _ B0))),Z0,G1,X. reflexivity.
Qed.
Import NpcDeepLdIqRpKill.
Definition sel:=L 157087 551 257.
Definition killbit:=L 157097 565 56.
Lemma wires:drives killbit 1 (VExprBinOp VBinShr (ArbBus.expr kills)
  (VExprBinOp VBinMul (op sel) (RV.num 1))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque kills.
Lemma tested d st:observed d st ->
 flag st 157097=flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route (word st 157087)))).
Proof.
 intros H. pose proof wires as D.
 assert (W:atwidth sel 6) by (vm_compute;repeat constructor;discriminate).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [T F].
 pose proof NpcDeepLdIqRpKill.size as K.
 pose proof (ArbBus.evaluate _ _ _ H NpcDeepLdIqRpKill.valid) as X. rewrite K in X. destruct X as [B E].
 set (z:=ArbBus.val st kills) in *. set (q:=word st (id sel)) in *.
 assert (P:rd d st (id killbit)=value 1 (Z.shiftr z q mod 2^1)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
   unfold op,node. cbn [evalExpr]. unfold rd in F. rewrite F.
   change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (z mod 2^64) (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr z q mod 2^1)).
   rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 change (flag st (id killbit)=flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))). unfold flag at 1. rewrite (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D) P).

 change (0<=q<64) in T.
 pose proof (ArbBus.slice d st kills q 1 _ H NpcDeepLdIqRpKill.valid ltac:(lia) ltac:(lia) ltac:(rewrite K;lia) (NpcDeepLdIqRpKill.field q T)) as V.
 change (bitSlice z q (q+1)=word st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))) in V.
 unfold flag. rewrite <- V. rewrite bitSlice_alt by lia.
 unfold bitSlice'. replace (q+1-q) with 1 by lia. now rewrite Z.shiftr_div_pow2 by lia.
Qed.
End PipelineLoadHeldMmDead.
