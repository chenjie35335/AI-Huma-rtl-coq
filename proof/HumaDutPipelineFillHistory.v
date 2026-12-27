From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.
From Huma Require Import HumaDutPipelineFillMux.
Import PipelineFillMux.
From Huma Require Import HumaDutPipelineFillLine.

From Huma Require Import HumaDutPipelineFillStage HumaDutGprPermit.

From Huma Require Import HumaDutPipelineFillStep HumaDutPipelineMshrAlloc.
Import PipelineFillStep.
Module PipelineFillHistory.
Definition coherent st:=flag st 271488=true -> resident st /\ flag st 185496=true.
Theorem invariant init env s j:DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in stored st /\ coherent st.
Proof.
 induction j as [|j IH];[lia|]. intros L J. cbv zeta.
 destruct (transition _ _ _ _ L) as [V [X M]].
 destruct (PipelineFillStage.step _ _ _ _ L) as [F G].
 destruct (MatchDecodeBus.powered (env j)) eqn:P.
 - pose proof (DutEdge.previous _ _ _ _ L) as B.
   assert (Y:(0<j)%nat) by (destruct j;[rewrite (GprPermit.reset0 _ _ _ _ B) in P;discriminate P|lia]).
   destruct (IH B Y) as [S0 C].
   destruct (Frame.at_edge _ _ _ _ B) as [d H].
   split.
   + intros T. apply V in T as [_ R]. destruct (owns _ _ H S0 R) as [I Z0]. rewrite X.
     exact (M _ I eq_refl Z0).
   + intro T. pose proof (proj1 F T) as [_ A].
     assert (E:flag (fst(s j)) 185245=false).
     { destruct (flag (fst(s j)) 271488) eqn:U.
       - exact (proj1 (stalled _ _ H A (proj1 (C U)))).
       - rewrite (PipelineFillView.ready _ _ H),U. reflexivity. }
     assert (R:retained (fst(s j))) by (exact (conj (proj1 A) (early _ _ H E))).
     pose proof (proj2 V (conj eq_refl R)) as Active.
     destruct (owns _ _ H S0 R) as [I Z0].
     assert (D:Z.testbit (word (fst(s j)) 186007) (head (fst(s j)))=false).
     { destruct (Z.testbit (word (fst(s j)) 186007) (head (fst(s j)))) eqn:Q;[|reflexivity].
       pose proof (PipelineMshrAlloc.exclusive _ _ _ H I Q) as U.
       change (Z.testbit (word (fst(s j)) 185794) (head (fst(s j)))=true) in Z0.
       rewrite U in Z0. discriminate Z0. }
     destruct (Frame.at_edge _ _ _ _ L) as [e U].
     destruct (route _ _ U) as (A1&A2&A3).
     rewrite (A3 Active),X in A2.
     split;[split;[exact T|]|rewrite A1,Active;reflexivity].
     rewrite (G A),(proj2 (PipelineFillLine.read _ _ _ _ L)),A2,
       (PipelineFillLine.stable _ _ _ _ _ L I D).
     exact (proj2 (PipelineFillLine.read _ _ _ _ B)).
 - split.
   + intros T. apply V in T as [R _]. discriminate R.
   + intros T. apply F in T as [R _]. discriminate R.
Qed.
Theorem aligned init env s j:DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in flag st 177695=flag st 271488.
Proof.
 intros L J. cbv zeta. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (ReadRoute.bit_value _ _ _ _ (matched _ _ H)).
 destruct (flag (fst(s j)) 271488) eqn:X;[|reflexivity].
 destruct (proj2 (invariant _ _ _ _ L J) X) as [[_ T] F]. rewrite T,F,Z.eqb_refl. reflexivity.
Qed.
End PipelineFillHistory.
