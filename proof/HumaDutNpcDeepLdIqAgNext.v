From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutRetire.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.

From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutWbRob HumaDutNpcDeepLdIssue HumaDutFrontRetired HumaDutNpcDeepTagUnited.

Import NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqClash.

From Huma Require Import HumaDutPipelineCoverage.
From Huma Require Import HumaDutStqFastGate HumaDutStqDataMerge HumaDutCsrPathIqLoadPending.
From Huma Require Import HumaDutNpcDeepLdIqAgLive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutCsrPathIqLoadMatch HumaDutCsrPathIqPairUnique HumaDutStateNextProducer
 HumaDutStqFastTypeQBHeldCsr.
From Huma Require Import HumaDutStqFastTypeQBHeldDelivery HumaDutStqFastTypeQBHeldRelay.
Module NpcDeepLdIqAgNext.
Theorem delayed init env s j i a n z :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 DutTrace.signal (env j) reset_n_id 1 1 -> a<>0 ->
 StateNextProducer.int_result (fst(s(S j))) n a z -> (12<=i<16)%nat ->
 StqDataMerge.hit (fst(s j)) a (StqFastGate.feed i)=false.
Proof.
 intros L N R A U I. apply not_true_iff_false. intro H.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a1&b&c&d&_&_&_&_&_&Z0&_).
   discriminate (Retire.unique _ _ _ _ _ R Z0). }
 assert (K:StqFastTypeQPlain.no_atomic s (S j)) by (intros t b Y;apply N;lia).
 destruct (NpcDeepLdIqAgLive.owner _ _ _ _ i a P K I H J) as (q&m&Q&S0&B&E&V&C).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as Cov.
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ (S j) n a z L Cov ltac:(lia) A
  (CsrPathIqLoadMatch.memory _ _ _ _ (S j) a L N ltac:(lia) A) (or_introl U)) as [Active T].
 destruct U as (w&l&r&M&F&_&Z0&_).
 pose proof (proj1 (CsrPathIqPairUnique.next _ _ _ _ j m n L N ltac:(lia)
   (StqFastTypeQBHeldSeedOwner.rst _ _ R) (StqFastTypeQBHeldCsr.powered _ _ _ _ _ P F)
   (conj V (fun D=>A (eq_trans (eq_sym C) D))) Active (eq_trans C (eq_sym T)))) as D. subst m.
 pose proof (proj1 (proj1 Active)) as Nb.
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as [u [U [-> X]]].
 pose proof (proj2 (StqFastTypeQBHeldDelivery.enabled _ _ _ _ _ P F)) as Y.
 assert (Z1:WbRob.rob_idx (fst(s(S j))) (StqFastTypeQBHeldSelectAlu.win u)=Z.of_nat n).
 { rewrite <-Z0,Z2Nat.id;[reflexivity|exact (proj1 (bitSlice_bounds 101 108 _))]. }
 destruct (proj1 (proj2 (proj2 (proj2 Cov))) n Nb (S j) u ltac:(lia) U Y Z1) as (k&(T0&G&D&J0&X0&W)&K0).
 assert (O:active s j q).
 { pose proof (DutEdge.previous _ _ _ _ P) as P0.
   assert (K1:StqFastTypeQPlain.no_atomic s j) by (intros t b Y1;apply N;lia).
   destruct (NpcDeepTagUnited.maintained _ _ _ _ P0 K1 (FrontRetired.pending _ _ _ _ P0 K1)) as [Dr [_ G1]].
   exact (NpcDeepLdIssue.maintained _ _ _ _ _ P0 Q Dr G1 (CsrPathIqLoadPending.closes _ _ _ _ P0 K1)). }
 apply (NpcDeepLdIqClash.excluded _ _ _ _ _ _ k u P J Q O B E).
 split;[lia|]. split;[exact G|]. split;[exact D|]. split;[exact J0|].
 split;[exact X0|]. intros p D0;apply W;lia.
Qed.
End NpcDeepLdIqAgNext.
