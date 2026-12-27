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
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
Module NpcDeepLdDirect.
Import ReadZero NpcDeepLdMask ExLoadQueue.
Definition checkbit x := VExprBinOp VBinShr (ArbBus.expr NpcDeepLdEligible.direct)
 (VExprBinOp VBinMul (op x) (RV.num 1)).
Definition quick c l a :=
 proper 1 a /\ drives l 1 (checkbit (first (data c))) /\
 drives (live_in (data c)) 1 (la (tap_expr 1 a) (op l)).
Lemma checked c: In c ports -> exists l a,quick c l a.
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]].
 - exists (L 94367 57 168),(t (L 245617 855 766) 4 3). vm_compute;repeat constructor;discriminate.
 - exists (L 94365 57 167),(t (L 245617 855 766) 4 2). vm_compute;repeat constructor;discriminate.
 - exists (L 94363 57 166),(t (L 245617 855 766) 4 1). vm_compute;repeat constructor;discriminate.
 - exists (L 94361 57 165),(t (L 245617 855 766) 4 0). vm_compute;repeat constructor;discriminate.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma check x l:atwidth x 6 -> drives l 1 (checkbit x) ->
 flag st (id l)=Z.testbit (ArbBus.val st NpcDeepLdEligible.direct) (word st (id x)).
Proof.
 intros A D. destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [T F].
 pose proof (ArbBus.evaluate _ _ _ H NpcDeepLdEligible.direct_ok) as G.
 change (good d st 64 (ArbBus.expr NpcDeepLdEligible.direct) (ArbBus.val st NpcDeepLdEligible.direct)) in G.
 destruct G as [B E]. set (v:=ArbBus.val st NpcDeepLdEligible.direct) in *. set (q:=word st (id x)) in *.
 assert (P:rd d st (id l)=value 1 (Z.shiftr v q mod 2^1)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,checkbit,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
   unfold op,node. cbn [evalExpr]. unfold rd in F. rewrite F.
   change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (v mod 2^64) (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr v q mod 2^1)).
   rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag. rewrite (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D) P).
 rewrite <-Reclaim.extract by lia. rewrite bitSlice_alt by lia. unfold bitSlice'. replace (q+1-q) with 1 by lia. now rewrite Z.shiftr_div_pow2 by lia.
Qed.
Theorem direct c: In c ports -> flag st (id (live_in (data c)))=true ->
 NpcDeepLdAg.sent st (word st (id (first (data c))))=true.
Proof.
 intros I A. destruct (checked c I) as (l&a&V&D&U).
 destruct (proj1 (Forall_forall _ _) all _ I) as (_&_&W&_).
 pose proof (logical d st H _ _ _ _ _ U (RobFlags.bit_at _ _ H _ V)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ D))) as T.
 rewrite (ReadRoute.bit_value _ _ _ _ T),andb_true_iff,(check _ _ W D) in A.
 destruct (NpcDeepLdAg.sent _ _) eqn:S;[reflexivity|].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ W)) as Q.
 rewrite (proj1 (NpcDeepLdEligible.idle d st _ H Q S)) in A. discriminate (proj2 A).
Qed.
End Circuit.
End NpcDeepLdDirect.
