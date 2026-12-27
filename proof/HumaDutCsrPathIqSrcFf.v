From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutMatchExtract.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitFast.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqStage.
Module CsrPathIqSrcFf.
Import MatchExtract GprIqLayout GprIqStage WbRobMask.
(* The INT IQ stores source registers independently of the branch-mask field. *)
Inductive field_id:=Tag1 | Tag2 | En1 | En2.
Definition controls:=[Tag1;Tag2;En1;En2].
Definition width p:=match p with Tag1 | Tag2=>7 | _=>1 end.
Definition start p:=match p with Tag1=>151|Tag2=>144|En1=>125|En2=>124 end.
Definition delta p:=match p with Tag1=>20|Tag2=>24|En1=>17|En2=>21 end.
Definition location i p:=regcell (GprIqLayout.base i+delta p).
Definition ff_b (f:lookup_fn) i p:=
 let l:=location i p in let w:=width p in
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k z true None e) =>
    (k=?id l) && (z=?w) && GprPermitFast.same e (RV.resize w (tap_expr w (t (dst (cell i)) 165 (start p))))
 | _=>false end.
Lemma certificate: let f:=cache GprIqLayout.ps in
 forallb (fun i=>forallb (ff_b f i) controls) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wired i p: (i<64)%nat ->
 Capture.ff (width p) (GprIqLayout.full (location i p) (width p)) (t (dst (cell i)) 165 (start p)).
Proof.
 intro I. destruct (verified _ I) as (_&_&_&D&_).
 assert (P:In p controls) by (unfold controls;destruct p;cbn;auto 10).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) certificate i
   (proj2 (in_seq 64 0 i) ltac:(lia))) p P) as F.
 unfold ff_b in F. cbv zeta in F. rewrite cache_ok in F.
 split;[reflexivity|]. split;[destruct p;cbn [width];lia|].
 split.
 - split;[exact (width_of _ _ _ D)|].
   destruct p;cbn [width start Capture.len Capture.shifted offset size t];vm_compute;repeat constructor;discriminate.
 - change (row_at cells (ReadZero.page (location i p)) (idx (location i p))=Some
    (RV.Eqn (id (location i p)) (width p) true None
      (RV.resize (width p) (Capture.rhs (width p) (t (dst (cell i)) 165 (start p)))))).
   destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in F. destruct F as [[-> ->] A]. rewrite (GprPermitFast.same_ok _ _ A).
   destruct p;reflexivity.
Qed.
Lemma position i p : seek (stored i) (start p) (width p)=Some (id (location i p),0).
Proof. destruct p;reflexivity. Qed.
Lemma sampled d st next i p :
 observed d st -> DutEdge.updates d st next -> (i<64)%nat ->
 cut (held next i) (start p) (width p)=cut (word st (id (dst (cell i)))) (start p) (width p).
Proof.
 intros H U I. pose proof (Capture.capture _ _ _ H U _ _ _ (wired i p I)) as X.
 assert (A:word next (id (location i p))=cut (word st (id (dst (cell i)))) (start p) (width p))
    by (destruct p;exact X).
 destruct (fields _ I) as [W N].
 unfold held. rewrite (extract _ _ (start p) (width p) _ _ W ltac:(destruct p;cbn [start];lia)
    ltac:(destruct p;cbn [width];lia) ltac:(rewrite N;destruct p;cbn [start width];lia) (position i p)).
 rewrite A. change (cut (bitSlice (word st (id (dst (cell i)))) (start p) (start p+width p)) 0 (width p)=cut (word st (id (dst (cell i)))) (start p) (width p)). rewrite (nested _ (start p) (width p) 0 (width p)) by (destruct p;cbn [start width];lia).
 now rewrite Z.add_0_r.
Qed.
End CsrPathIqSrcFf.
