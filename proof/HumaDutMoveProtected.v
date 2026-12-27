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
From Huma Require Import HumaDutGuard HumaDutEdge HumaDutAddMove HumaDutStqDataFold HumaDutArbResults.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextProducer HumaDutStateNextTimeline
 HumaDutStateNextPlan HumaDutStateNextRefine HumaDutStateNextHistory HumaDutStqDataArch
 HumaDutPrfPort HumaDutReadZero HumaDutStqDataVersion.
From Huma Require Import HumaDutValidation.
From Huma Require Import HumaDutCsrPathIqAfterDisjoint.
Module MoveProtected.
Import StateNextTimeline StateNextLocal StateNextPlan StateNextHistory StateNextRefine.
Definition same y :=
 let r:=regno (fst y) in
 ReadZero.id (PrfPort.tag (snd y)) =?
 ReadZero.id (PrfPort.tag (StqDataArch.port_at (StqDataArch.entry_at r))).
Lemma checked : forallb same paths=true.
Proof. vm_compute;reflexivity. Qed.
Lemma register start env s k r :
 DutTrace.legal start env s (S k) -> 0<r<32 ->
 StqDataArch.tag_at (fst (s (S k))) r=last_tag env s r k.
Proof.
 intros L B. destruct (proj1 (all_registers _) B) as [y [I R]].
 pose proof (proj1 (forallb_forall _ _) checked _ I) as T.
 unfold same in T. apply Z.eqb_eq in T.
 rewrite <-R,<- (tag _ _ _ _ _ L I).
 unfold physical,StqDataArch.tag_at. rewrite T. reflexivity.
Qed.
Definition discipline := CsrPathIqAfterDisjoint.discipline.
Lemma quiet start env s k r :
 DutTrace.legal start env s (S (S k)) -> DutTrace.signal (env (S (S k))) reset_n_id 1 1 ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 discipline s (S (S k)) -> 0<r<32 ->
 let a:=StqDataArch.tag_at (fst (s (S (S k)))) r in
 a<>0 -> ArbResults.results (fst (s (S k))) a=[].
Proof. exact (CsrPathIqAfterDisjoint.protected start env s k r). Qed.
Lemma prior prev k i r : fst (StqDataVersion.version prev k i r)<>k ->
 snd (StqDataVersion.version prev k i r)=StqDataArch.tag_at prev r.
Proof.
 induction i as [|h IH];[reflexivity|]. cbn [StqDataVersion.version].
 destruct (StqDataFold.hit prev h r);[contradiction|exact IH].
Qed.
Theorem stable start env s k i x :
 DutTrace.legal start env s (S k) -> PhysicalGuard.active (fst (s (S k))) ->
 discipline s k ->
 let v:=AddMove.version (fst (s k)) k i x in
 snd v<>0 -> fst v<>k -> ArbResults.results (fst (s (Nat.pred k))) (snd v)=[].
Proof.
 intros L A D. destruct (Validation.age4 _ _ _ _ L A) as [B G].
 destruct k as [|[|k]];try lia.
 unfold AddMove.version. cbv zeta. destruct (bitSlice x 15 20 =? 0) eqn:Z;[contradiction|].
 apply Z.eqb_neq in Z. intros N F. rewrite (prior _ _ _ _ F) in N |- *.
 assert (R:0<=bitSlice x 15 20<32) by exact (bitSlice_bounds 15 20 x).
 exact (quiet start env s k (bitSlice x 15 20) (DutEdge.previous _ _ _ _ L) (G (S (S k)) ltac:(lia)) (G (S k) ltac:(lia)) D ltac:(lia) N).
Qed.
End MoveProtected.
