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
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
From Huma Require Import HumaDutNpcDeepLdBrPins.
Module NpcDeepLdBrRead.
Import NpcDeepLdBranches.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G:=(good d st).
Local Notation B:=(PhysicalGuard.read d st).
Lemma masked_value x y p b : B (id (go x)) b -> site x y p ->
 G 32 (ref (data y)) (if b then StqFastTypeQBOr.code st (ordinal p) else 0).
Proof.
 intros Y [_ [V R]]. apply StqFastTypeQBMatrix.test in R. destruct (StqFastTypeQBOr.payload _ _ H _ V) as [C T].
 assert (M:ev d st (fill (go x)) = value 32 (if b then Z.ones 32 else 0)).
 { unfold ev,fill,ref,node,join,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in Y. rewrite Y. destruct b;reflexivity. }
 split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply Pack.resize_same;[lia|destruct b;lia|].
 unfold ev in T,M |- *. unfold send. cbn [evalExpr]. rewrite T,M. destruct b.
 - change (value 32 (Z.land ((StqFastTypeQBOr.code st (ordinal p) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (StqFastTypeQBOr.code st (ordinal p))).
   rewrite Z.land_ones by lia. now rewrite !Zmod_mod,(Z.mod_small _ _ C).
 - change (value 32 (Z.land ((StqFastTypeQBOr.code st (ordinal p) mod 2^32) mod 2^32) 0) = value 32 0).
   now rewrite Z.land_0_r.
Qed.

Definition vec i ps:=fold_right Z.lor 0 (map (fun p=>StqFastTypeQBOr.code st (ordinal p)) (selected st i ps)).
Lemma evaluate i x xs y ys ps:0<=i<8 -> chain i (x::xs) ps -> tree (x::xs) (y::ys) ps ->
 Forall legal ps -> G 32 (ref (union y)) (vec i ps).
Proof.
 intros I. revert x xs y ys. induction ps as [|[p r] ps IH];intros x xs y ys T C L;[destruct xs;contradiction|].
 inversion L as [|? ? [o [O K]] M];subst.
 assert (W:stage x i (p,r)).
 { destruct xs,ps;cbn [chain] in T;tauto. }
 assert (U:at_pin (mask p) 8).
 { destruct K as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&D). unfold at_pin,Frame.located. unfold drives in D.
   cbn [fst] in D. rewrite D;split;reflexivity. }
 pose proof (decision d st H x i p r (proj1 K) U I W) as E.
 assert (A:site x y (p,r)) by (destruct xs,ys,ps;cbn [tree] in C;tauto).
 pose proof (masked_value _ _ _ _ E A) as V.
 unfold vec. cbn [selected filter fst].
 destruct xs as [|z zs].
 - destruct ps;[|contradiction]. destruct ys;[|cbn [tree] in C;tauto]. cbn [tree] in C. rewrite (proj2 C).
   destruct (choice st i p);cbn [map fold_right snd filter selected];[rewrite Z.lor_0_r|];exact V.
 - destruct ys as [|u us];[destruct ps;cbn [tree] in C;tauto|].
   destruct T as [_ [J K0]]. destruct C as [_ [D C0]]. apply StqFastTypeQBMatrix.test in D.
   pose proof (StqFastTypeQBOr.merged _ _ H _ _ _ _ _ D (IH _ _ _ _ K0 C0 M) V) as X.
   destruct (choice st i p);cbn [map fold_right snd].
   + rewrite Z.lor_comm. exact X.
   + rewrite Z.lor_0_r in X. exact X.
Qed.
End Run.
End NpcDeepLdBrRead.
