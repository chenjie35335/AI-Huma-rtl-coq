From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutMatchDecodeBus HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrConflict HumaDutStqFastTypeQBWakeCsrOrigin.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrRecent.
Module StqFastTypeQBWakeCsrWindow.
Import CsrNormalSlotMux CsrNormalSlotGate CsrNormalSlotHistory StqFastTypeQBWakeCsrConflict
 StqFastTypeQBWakeCsrRecent.
Definition consecutive (s:nat->IFF) p :=
 exists q,(0<q)%nat /\ flag (fst(s q)) 52741=true /\
  (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)).
Lemma local init env s p :
 DutTrace.legal init env s p -> (0<p)%nat -> ~consecutive s p -> available (fst(s p)).
Proof.
 destruct p as [|p];[lia|]. intros L P N.
 split.
 - destruct (flag (fst(s(S p))) 52738) eqn:M;[|reflexivity].
   destruct (prior _ _ _ _ L M) as [B Y]. exfalso. apply N. exists p. auto.
 - destruct (flag (fst(s(S p))) 52753) eqn:A;[|auto].
   destruct (flag (fst(s(S p))) 56672) eqn:M;[|auto].
   destruct (both _ _ _ _ L A M) as [B [Y V]]. destruct p as [|p];[lia|].
   destruct (prior _ _ _ _ (DutEdge.previous _ _ _ _ L) Y) as [K X].
   exfalso. apply N. exists p. auto.
Qed.
Lemma slice init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> occupied (fst(s j))=true ->
 (0<last_load s j<j)%nat /\ DutTrace.legal init env s (last_load s j).
Proof.
 induction j as [|j IH];[lia|]. intros L B V.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H X]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 destruct (CsrNormalSlotGate.next _ _ H _ _ _ J U X V) as [Z [W _]].
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [[_ Y]|[K R]].
 { unfold MatchDecodeBus.powered,flag,word in Z. change (sfind 2 (env j)=value 1 0) in Y. rewrite Y in Z. discriminate. }
 cbn [last_load]. destruct (load (fst(s j)));[split;[lia|exact P]|].
 destruct W as [W|W];[discriminate|].
 destruct (IH P K W) as [N Q]. split;[lia|exact Q].
Qed.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 ~consecutive s (last_load s j) ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L B G X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (slice _ _ _ _ L B V) as [[K _] P].
 exact (StqFastTypeQBWakeCsrOrigin.clear _ _ _ _ v L B (local _ _ _ _ P K X) G).
Qed.
End StqFastTypeQBWakeCsrWindow.
