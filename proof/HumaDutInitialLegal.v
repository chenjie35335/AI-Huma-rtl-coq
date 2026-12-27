From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
Module InitialLegal.
Import DutInitial InitialSweep InitialBoot InitialPass.
Lemma built m ins outs rows : ready m ins outs rows ->
 Forall (typed (declsVModuleDecl m)) (rows++outs).
Proof.
 intros (M & I & O & R & _). unfold generated_module,packed_circuit in M. rewrite I,O in M.
 assert (W:Forall NS.wf (rows++outs)).
 { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
 assert (S:Forall sized (rows++outs)).
 { apply Forall_app. exact (conj (widths _ _ R) (widths _ _ O)). }
 assert (A:Forall DutEdge.resized (rows++outs)).
 { apply Forall_app. exact (conj (DutEdge.pages_resized _ _ R) (DutEdge.pages_resized _ _ O)). }
 apply Forall_forall. intros e J.
 exact (conj (circuit_domain _ _ _ _ _ _ M R e (proj1 (in_app_iff _ _ _) J))
   (conj (proj1 (Forall_forall _ _) W e J)
    (conj (proj1 (Forall_forall _ _) S e J) (proj1 (Forall_forall _ _) A e J)))).
Qed.
Lemma transport s s' e : DutTrace.defined s e ->
 hfind [HEltVid (RV.lhs e)] s'=hfind [HEltVid (RV.lhs e)] s ->
 DutTrace.defined s' e.
Proof.
 unfold DutTrace.defined,DutTrace.signal,sfind. intros D E. now rewrite E.
Qed.
Theorem one m ins outs rows : ready m ins outs rows -> settled m ins outs rows.
Proof.
 intro B. pose proof B as (_ & I & O & R & _).
 destruct (audit _ _ _ I O R) as [Out (t & u & Init & C)].
 assert (P:Permutation (rows++outs) (rows++rotate outs)).
 { apply Permutation_app_head. destruct outs;[reflexivity|apply Permutation_cons_append]. }
 pose proof (Permutation_NoDup (Permutation_map RV.lhs P) (dut_unique _ _ R O)) as N.
 pose proof (Permutation_Forall P (built _ _ _ _ B)) as T.
 assert (F:HMapStrEmpty (fst (boot ins rows))) by (rewrite (starts _ _ _ _ B);exact Logic.I).
 destruct (pass _ _ _ _ _ C N T F (provided _ _ _ _ _ B Init)) as [Fix Def].
 exists 1%nat. split;[exact Fix|].
 apply Forall_forall. intros e E. pose proof (Permutation_in _ P E) as J.
 destruct (RV.clocked e) eqn:Clk;[|exact (proj1 (Forall_forall _ _) Def _ J Clk)].
 assert (Y:In e (DutTrace.regs rows)).
 { apply filter_In. split;[|exact Clk]. apply in_app_iff in E as [A|A];[exact A|].
   pose proof (proj1 (Forall_forall _ _) Out _ A). congruence. }
 refine (transport (fst (boot ins rows)) _ _ _ (EdgeState.frame_register _ _ _ _ N J Clk F)).
 rewrite (starts _ _ _ _ B). apply defined_zero.
 - exact (proj1 (Unique.sound _ _ _ Init)).
 - exact (proj1 (proj2 (proj2 (proj1 (Forall_forall _ _) T _ J)))).
 - apply in_or_app. now right.
Qed.
Theorem reset : exists start env snapshots,DutTrace.legal start env snapshots 0%nat.
Proof.
 destruct initialized as (m & ins & outs & rows & R).
 destruct (legal_zero _ _ _ _ R (one _ _ _ _ R)) as [trace L].
 eexists. eexists. exists trace. exact L.
Qed.
End InitialLegal.
