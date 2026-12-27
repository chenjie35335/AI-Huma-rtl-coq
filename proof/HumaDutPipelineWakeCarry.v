From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutRobDoneIndex.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutMatchDecodeBus HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch
 HumaDutStqFastTypeQBHeldDest HumaDutNpcDeepLdIqReturn HumaDutGprIqLayout HumaDutStqFastTypeQPlain
 HumaDutPipelineCoverage HumaDutStateNextLocal.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldLong
 HumaDutNpcDeepLifeWait HumaDutGuard HumaDutWbRobCommit.
Module PipelineWakeCarry.
Import MatchDecodeBus WbRobRetained Bus LoadLogic CsrPathRowIssue CsrPathRowLaunch.
Theorem carry init env s k u :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 (0<k)%nat -> (u<6)%nat -> powered (env k)=true -> powered (env (S k))=true ->
 flag (fst(s k)) (emit u)=true ->
 let n:=Z.to_nat (tag (fst(s k)) u) in
 StateNextLocal.active (fst(s(S k))) n /\
 Z.testbit (RobIndex.phy_pending (fst(s(S k))) n) 0=true /\
 recorded_tag (fst(s(S k))) n=StqFastTypeQBHeldDest.dest (fst(s k)) u.
Proof.
 intros L N K U R R1 E n.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 assert (A:(n<128)%nat /\ tag (fst(s k)) u=Z.of_nat n).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg u))) as B.
   change (0<=tag (fst(s k)) u<128) in B. unfold n. lia. }
 destruct A as [X Y].
 destruct (PipelineCoverage.combined _ _ _ _ L N) as [C [_ [_ [O [D _]]]]].
 pose proof (PipelineJoint.sufficient _ _ _ _ L N C) as T.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L N T k n u ltac:(lia) X U E Y R ltac:(lia)) as [F [V W]].
 assert (Run:forall q,(k<=q<S k)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. replace q with k by lia. exact (WbRobCommit.running _ _ _ _ P (NpcDeepLifeWait.power _ _ _ _ P R)). }
 assert (St:StqFastTypeQBHeldLong.start s (S k) n u k).
 { split;[lia|exact (conj E (conj Y Run))]. }
 destruct (StqFastTypeQBHeldSpan.span _ _ _ (S k) n u k L ltac:(lia) X U St F V W (D n X) O
    ltac:(intros q Q;lia) ltac:(intros q Q;lia)) as [Un Z].
 destruct (Z R1) as [A B].
 split;[split;[exact X|split;[exact (StqFastTypeQBHeldWaiting.window _ _ _ _ _ L ltac:(lia) A)|intro D0;rewrite D0,Z.bits_0 in B;discriminate]]|].
 split;[exact B|].
 refine (StqFastTypeQBHeldDest.owner _ _ _ _ n k u L X _ Run).
 split;[lia|exact (conj U (conj E (conj Y (conj F Un))))].
Qed.
End PipelineWakeCarry.
