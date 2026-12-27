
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

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqDataVersion.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutMatchReplay HumaDutStqDataTag
 HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutFrontRetired HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutEdge HumaDutStqFastTypeQBHeldQuiet HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutGprPermit HumaDutMatchDecodeBus.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce.
From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeName HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.

Import StqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBHeldWideTime
 HumaDutStqDataForward.

From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce HumaDutRobDoneIndex
 HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBWakeCompact.
Import StqFastTypeQBHeldWideTime StqDataForward.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeRelease HumaDutStqFastTypeQBWakeDemand
 HumaDutStqFastTypeQBWakeFree HumaDutStqFastTypeQBDDecoded HumaDutStateNextLocal
 HumaDutRobDoneSurvivor HumaDutCsrPathPendingBit HumaDutReadZero HumaDutWbRobEdge.
Module StqFastTypeQBWakeStart.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer.
Import StqFastTypeQBWakeCover StqFastTypeQBWakeDemand LoadLogic.
Definition owner (s:nat->IFF) q v n :=
 has (fst(s q)) v n /\ Z.testbit (RobIndex.phy_pending (fst(s q)) n) 0=true.
Definition released (s:nat->IFF) a b v q n :=
 (q=a /\ flag (fst(s a)) (StqFastTypeQBWakeCompact.busy b)=false /\
   owner s a v n /\
   (asleep (fst(s a)) v=false \/ flag (fst(s a)) (ReadZero.id (pulse (entry b)))=true)) \/
 (StqFastTypeQBWakeBus.awakened (fst(s q)) v=true /\ ((a<q)%nat -> owner s q v n)).
Definition response (s:nat->IFF) a b v q k :=
 forall n, owner s (S q) v n -> released s a b v q n ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> retained s q v).
Lemma earlier init env s j q v n :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (q<j)%nat -> owner s (S q) v n ->
 WbRobEdge.replaced (fst(s q)) n=false -> owner s q v n.
Proof.
 intros L N Q [[A T] B] R.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N))) as D.
 pose proof (StqDataTag.prefix _ _ _ _ (S q) L ltac:(lia)) as P.
 destruct (StateNextLocal.previous _ _ _ _ _ P (RobSurvivor.all_steps _ _ _ _ L D q ltac:(lia)) A R) as [U V].
 split;[exact (conj U (eq_trans (eq_sym V) T))|]. apply not_false_iff_true. intro C.
 rewrite (CsrPathPendingBit.stable _ _ _ _ q n 0 P (proj1 (proj1 A)) ltac:(lia)
    ltac:(intros p F;replace p with q by lia;exact R) C) in B. discriminate.
Qed.
Lemma recover init env s j i x a b k p q :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> MatchReplay.dispatched s j i=x -> StqFastTypeQPlain.no_atomic s (S j) ->
 span env s j i a b -> last (std s j i) a j k p -> (a<=q<k)%nat ->
 let v:=snd (rs2 (fst(s j)) j i x) in response s a b v q k -> StqFastTypeQBWakeCover.response s a b v q k.
Proof.
 intros L E I DX N B V Q v R n A T D.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (PipelineJoint.plain s _ j N ltac:(lia)) as Nj.
 pose proof (proj1 V) as Y.
 apply (R n (conj A T)).
 destruct D as [[-> F]|D].
 - left. split;[reflexivity|]. split;[exact F|].
   pose proof (StqFastTypeQBWakeName.name _ _ _ _ _ _ _ _ Lj E I Nj B DX) as X.
   pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ Lj Nj B) as G.
   pose proof (proj1 (proj1 (proj2 (proj2 (proj1 B))))) as H.
   destruct a as [|a].
   + pose proof (StqFastTypeQBHeldQuiet.rst env O (proj1 (proj1 (proj2 (proj1 (proj1 B))) O ltac:(lia)))) as P.
     change (MatchDecodeBus.powered (env O)=true) in P. rewrite (GprPermit.reset0 _ _ _ _ L) in P. discriminate.
   + destruct (StqFastTypeQBWakeRelease.reason init env s a b
      (StqDataTag.prefix _ _ _ _ (S a) L ltac:(lia)) H G F) as [J W]. rewrite X in W.
     split;[|exact W]. exact (earlier init env s j (S a) v n L N ltac:(lia) (conj A T)
         (StqFastTypeQBWakeFree.fresh init env s j i (S a) b (S(S a)) n x L E I N B ltac:(lia) J X A)).
 - right. split;[exact D|]. intro U.
   apply (earlier init env s j q v n L N ltac:(lia) (conj A T)).
   apply not_true_iff_false. intro Y0.
   exact (StqFastTypeQBHeldQuiet.quiet init env s j i a b (S a) x L E I N B ltac:(lia)
     q ltac:(pose proof (time (fst(s j)) j i x);lia) n (proj1 A) Y0 (proj2 A)).
Qed.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> StqFastTypeQPlain.no_atomic s (S j) /\
 forall a b,span env s j i a b ->
 forall k p,last (std s j i) a j k p -> snd v<>0 ->
 (StqFastTypeQBHeldSeedOnce.pending s k (snd v) \/
  forall q,(a<=q<k)%nat -> response s a b (snd v) q k) /\
 StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v).
End StqFastTypeQBWakeStart.
