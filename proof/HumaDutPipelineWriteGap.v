From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutNpcDeepLdAg.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqDestDecode
 HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutExLoadAgUpdate
 HumaDutNpcDeepLdPacket HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdBound.
Module PipelineWriteGap.
Section Circuit.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma above q t a:0<=q<64 -> (0<t<a /\ a<h)%nat -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 ExLoadAgUpdate.accepted (fst(s a)) q=true -> (t+2<=a)%nat.
Proof.
 intros Q T A B.
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as K.
 destruct (NpcDeepLdIqDestDecode.find _ _ _ _ _ K Q ltac:(lia) B) as (j&m&V&_).
 pose proof (proj1 (NpcDeepLdIqGuard.issued_once _ _ _ _ L
   (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) a ltac:(lia) q Q
   (NpcDeepLdArrival.prior _ _ _ _ _ K Q ltac:(lia) B) (S j) m ltac:(lia) V)) as O.
 apply LdOwnerHistory.most_recent in O as [_ [_ D]].
 pose proof (proj1 V) as E. destruct (Nat.lt_ge_cases (S j) t) as [Y|Y];[|lia].
 rewrite (D t ltac:(lia)) in A. discriminate A.
Qed.
Theorem delay q t p:0<=q<64 -> (0<t<p /\ p<=h)%nat -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 NpcDeepLdAg.sent (fst(s p)) q=true -> (t+3<=p)%nat.
Proof.
 intros Q. induction p as [|p IH];[lia|]. intros P A V.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
 destruct (NpcDeepLdPacket.advanced _ _ _ _ _ K Q
   (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N p ltac:(lia) q Q))
   (NpcDeepLdBound.response _ _ H _ Q)
   (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) p ltac:(lia)) q Q) V) as [X Y].
 assert (C:(t<p)%nat) by (destruct (Nat.eq_dec t p) as [->|T];[congruence|lia]).
 destruct (ExLoadAgUpdate.accepted (fst(s p)) q) eqn:B.
 - pose proof (above q t p Q ltac:(lia) A B). lia.
 - specialize (IH ltac:(lia) A (Y eq_refl)). lia.
Qed.
End Circuit.
End PipelineWriteGap.
