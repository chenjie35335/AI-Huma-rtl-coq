From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutStqWrite HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.

Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQHit HumaDutStqFastTypeQGrant
 HumaDutStqFastTypeQRank HumaDutRobDoneSend HumaDutRobDoneOffers.
From Huma Require Import HumaDutStqFastTypeQBStdCompact HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module StqFastTypeQBStdDispatch.
Import StqFastTypeQBStdTree StqFastTypeQSend.
Definition issued i := nth i [(Pin 224615 440 595);(Pin 224617 455 278);(Pin 224618 457 9);(Pin 224619 457 35);(Pin 224620 457 61);(Pin 224621 457 87);(Pin 224622 457 113);(Pin 224623 457 139)] (Pin 0 0 0).
Definition selectors := [[(Pin 224469 123 557);(Pin 224471 134 203);(Pin 224473 134 207);(Pin 224475 134 211);(Pin 224477 134 215);(Pin 224479 134 219);(Pin 224481 134 223);(Pin 224484 134 227)];
[(Pin 224502 123 558);(Pin 224504 134 204);(Pin 224506 134 208);(Pin 224508 134 212);(Pin 224511 134 216);(Pin 224513 134 220);(Pin 224515 134 224);(Pin 224518 134 228)];
[(Pin 224538 123 559);(Pin 224541 134 205);(Pin 224543 134 209);(Pin 224545 134 213);(Pin 224547 134 217);(Pin 224549 134 221);(Pin 224551 134 225);(Pin 224553 134 229)];
[(Pin 224572 123 560);(Pin 224575 134 206);(Pin 224577 134 210);(Pin 224579 134 214);(Pin 224582 134 218);(Pin 224584 134 222);(Pin 224586 134 226);(Pin 224589 134 230)]].
Definition selected p i := nth i (nth p selectors []) (Pin 0 0 0).
Definition ctrl (x:tap) := Pin (Bus.key x) (Bus.page x) (Bus.index x).
Definition step p i := VExprBinOp VBinLAnd (ref (issued i)) (ref (selected p i)).
Fixpoint spec p t :=
 match t with
 | Merge _ a b=>spec p a /\ spec p b
 | Mask _ i r=>offset r=None /\ at_pin (selected p i) 1 /\ drives (ctrl r) 1 (step p i)
 end.
Local Definition port p := Result.P (Stq.id p) (Stq.pg p) (Stq.ix p).
Local Fixpoint test f p t :=
 match t with
 | Merge _ a b=>test f p a && test f p b
 | Mask _ i r=>match offset r with Some _ => false | None =>
   ResultCheck.atw_b f (port (selected p i)) 1 &&
   ResultCheck.drives_b f (port (ctrl r)) 1 (step p i) end
 end.
Local Lemma sound ps p t : test (ResultCheck.cache ps) p t=true -> spec p t.
Proof.
 induction t as [l i r|l a A b B]; cbn [test spec].
 - destruct (offset r);[discriminate|]. intro X. apply andb_prop in X as [U V].
   exact (conj eq_refl (conj (ResultCheck.atw_ok _ _ _ U) (ResultCheck.drives_ok _ _ _ _ V))).
 - intro X. apply andb_prop in X as [U V]. exact (conj (A U) (B V)).
Qed.
Local Definition pages := Eval vm_compute in
  let xs:=[0;123;134;440;444;455;456;457;459;460]%nat in let zs:=map Z.of_nat xs in
  map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O xs))).
Local Definition fired f i:= ResultCheck.drives_b f (port (issued i)) 1
 (VExprBinOp VBinLAnd (ref (sendp i)) (ref (store i))).
Local Lemma checked_ports : (let f:=ResultCheck.cache pages in
 forallb (fun p=>test f p (StqFastTypeQBStdCompact.ports p)) (seq 0 4) &&
 forallb (fired f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout p : (p<4)%nat -> spec p (StqFastTypeQBStdCompact.ports p).
Proof.
 intro P. pose proof checked_ports as C. cbv zeta in C. apply andb_prop in C as [A _].
 exact (sound _ _ _ (proj1 (forallb_forall _ _) A p (proj2 (in_seq 4 0 p) ltac:(lia)))).
Qed.
Lemma links i : (i<8)%nat -> drives (issued i) 1 (VExprBinOp VBinLAnd (ref (sendp i)) (ref (store i))).
Proof.
 intro I. pose proof checked_ports as C. cbv zeta in C. apply andb_prop in C as [_ A].
 exact (ResultCheck.drives_ok pages (port (issued i)) 1 _
    (proj1 (forallb_forall _ _) A i (proj2 (in_seq 8 0 i) ltac:(lia)))).
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sent p t i : (i<8)%nat -> spec p t -> route st t i -> flag_of st (issued i)=true.
Proof.
 induction t as [l k r|l a U b V];intro I.
 - intros [N [S D]] [<- X]. unfold pick in X. rewrite N in X.
   assert (E:flag st (id (ctrl r))=true) by (unfold flag;change ((word st (Bus.key r)=?1)=true);now rewrite X).
   rewrite (ReadRoute.bit_value d st _ _ (Stq.conjunction _ _ H _ _ _ _ _ D
      (flagbit d st H _ (StqFastTypeQHit.width _ _ (links k I))) (flagbit _ _ H _ S))) in E.
   exact (proj1 (andb_prop _ _ E)).
 - intros [A B] [T|T];[exact (U I A T)|exact (V I B T)].
Qed.
Theorem dispatch p i : (p<4)%nat -> (i<8)%nat -> route st (StqFastTypeQBStdCompact.ports p) i ->
 RobEnqueue.active st i /\ flag_of st (store i)=true /\ StqFastTypeQRank.req st i=true.
Proof.
 intros P I V. pose proof (sent p _ i I (layout p P) V) as E.
 destruct (checked i I) as (K&_&_&_&_&_&_&_&_&_&_&S&T).
 unfold flag_of in E. rewrite (ReadRoute.bit_value d st _ _ (Stq.conjunction _ _ H _ _ _ _ _ (links i I)
      (flagbit _ _ H _ T) (flagbit _ _ H _ S))) in E.
 apply andb_true_iff in E as [X Y]. unfold flag_of in X. rewrite K in X.
 pose proof (proj2 (RobSend.accept d st H i I) X) as A.
 split;[exact A|]. split;[exact Y|].
 unfold StqFastTypeQRank.req. rewrite <- (proj2 (proj2 (proj2 (StqFastTypeQGrant.links _ I)))).
 rewrite (wanted d st H i I),(proj1 (proj1 (RobOffers.eligible d st H i I (proj2 A)))),Y. reflexivity.
Qed.
End Net.
End StqFastTypeQBStdDispatch.
