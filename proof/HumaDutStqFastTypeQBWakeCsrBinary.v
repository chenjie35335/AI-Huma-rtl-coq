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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutCsrNormalSlotMux.

From Huma Require Import HumaDutStqDataTag HumaDutCsrPathRowIssue HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrCap HumaDutStqFastTypeQBWakeCsrDepart.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrMask HumaDutStqFastTypeQBWakeCsrThird
 HumaDutNpcDeepLdIqWakeEdge HumaDutNpcDeepLdIqWakeBus HumaDutEdge.
Module StqFastTypeQBWakeCsrBinary.
Import StqFastTypeQBWakeCsrThird CsrNormalSlotMux CsrPathRowIssue StqDataTag.
Lemma third init env s t j p : DutTrace.legal init env s j ->
 load (fst(s j))=true -> entry s t j O O -> (S t<p<=j)%nat -> waiting (fst(s p))=false.
Proof.
 intros L M E. pose proof E as [[T [I U]] [F _]].
 induction p as [|p IH];[lia|]. intro B.
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as Q.
 pose proof (proj1 (StqFastTypeQBWakeCsrCap.before _ _ _ _ _ (S p) L E M B)) as V.
 pose proof (proj1 (proj1 (CsrPathRowHistory.previous _ _ _ _ O Q I V))) as R.
 rewrite (edge _ _ _ _ Q R).
 destruct (Nat.eq_dec p (S t)) as [->|D].
 - rewrite F. exact (StqFastTypeQBWakeCsrMask.zero _ _ _ _ (DutEdge.previous _ _ _ _ Q)).
 - rewrite (U p ltac:(lia)),(IH ltac:(lia)). reflexivity.
Qed.
Theorem remaining init env s t p : DutTrace.legal init env s (S p) ->
 load (fst(s(S p)))=true -> entry s t (S p) O O -> (S t<p)%nat ->
 StqFastTypeQBWakeCsrDepart.transition (fst(s p)) ->
 exists b,NpcDeepLdIqWakeEdge.waiting b (fst(s p)) O=true /\
 NpcDeepLdIqWakeBus.awakened (fst(s p)) (NpcDeepLdIqWakeBus.tag b (fst(s p)) O)=true.
Proof.
 intros L G E Q (x&X&A). unfold StqFastTypeQBWakeCsrDepart.signal in A.
 apply andb_true_iff in A.
 assert (x=237029 \/ x=237030 \/ x=237031) by lia.
 destruct H as [->|[->| ->]].
 - exists false. exact A.
 - exists true. exact A.
 - pose proof (third _ _ _ _ _ p L G E ltac:(lia)) as V.
   change (flag (fst(s p)) 237031=false) in V. rewrite V in A. discriminate (proj1 A).
Qed.
End StqFastTypeQBWakeCsrBinary.
