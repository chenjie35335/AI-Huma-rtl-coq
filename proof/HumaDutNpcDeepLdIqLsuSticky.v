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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqUpdate
 HumaDutStqWrite HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadArray HumaDutLoadAddress.
Import Select ReadZero Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins
 LdOwnerUpdate ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdFree HumaDutResultCheck
 HumaDutNpcBankCheck HumaDutGuard HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLdIqLsuMark HumaDutPc.
Module NpcDeepLdIqLsuSticky.
Import ReadZero NpcBankCheck NpcDeepLdIqLsuMark.
Local Opaque lines NpcDeepLdWires.wires.
Definition second st q:=flag st (ff q 17).
Definition vio st q:=flag st (ff q 22).
Definition val st z:=word st (id z).
Definition merged st q:=let r:=lines q in
 parts (val st (r 1%nat)) (parts (parts (val st (r 2%nat)) (val st (r 3%nat)) 1 1)
  (parts (val st (regAt q 23)) (val st (regAt q 6)) 1 6) 2 7) 1 9.
Lemma latch f t o l:record_b (ResultCheck.cache f) t o l=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 1 true None (RV.resize 1 (slice (pin t) 10 o 1))).
Proof.
 unfold record_b. rewrite ResultCheck.cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Lemma logical_or d st l a b x y: observed d st -> drives l 1 (VExprBinOp VBinLOr (op a) (op b)) ->
 PhysicalGuard.read d st (id a) x -> PhysicalGuard.read d st (id b) y ->
 PhysicalGuard.read d st (id l) (x||y).
Proof.
 intros H W A B. apply (compute _ _ H _ _ _ _ _ _ W).
 unfold op,node,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in A,B.
 rewrite A,B. destruct x,y;reflexivity.
Qed.
Lemma at_mark q o: id (regAt q o)=ff q o.
Proof. reflexivity. Qed.
Lemma field7 st q:cut (merged st q) 7 1=val st (lines q 3%nat) mod 2.
Proof. unfold merged. rewrite !cut_split by lia. change (cut (parts (val st (lines q 2%nat)) (val st (lines q 3%nat)) 1 1) 0 1=val st (lines q 3%nat) mod 2). rewrite cut_split by lia. apply cut_zero;lia. Qed.
Lemma field8 st q:cut (merged st q) 8 1=val st (lines q 2%nat) mod 2.
Proof. unfold merged. rewrite !cut_split by lia. change (cut (parts (val st (lines q 2%nat)) (val st (lines q 3%nat)) 1 1) 1 1=val st (lines q 2%nat) mod 2). rewrite cut_split by lia. apply cut_zero;lia. Qed.
Lemma correct q:0<=q<64 -> let i:=Z.to_nat q in check (ResultCheck.cache maskbits) i=true.
Proof. intro Q. apply (proj1 (forallb_forall _ _) checked). apply in_seq;lia. Qed.
Lemma given init env s p q : DutTrace.legal init env s p -> 0<=q<64 ->
 let st:=fst(s p) in allocated st q=false -> val st (lines q 0%nat)=merged st q.
Proof.
 intros L Q st F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (correct q Q) as X. unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ X)))))) as W.
 rewrite !andb_true_iff in W. destruct W as [[[[[W0 W1] W2] W3] W4] W5].
 apply drive_ok in W0. set (r:=lines q) in *.
 destruct (LdOwnerPins.valid _ Q) as [A [B _]].
 pose proof (StqWrite.flagbit d st H _ A) as Z.
 change (PhysicalGuard.read d st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q))) (allocated st q)) in Z. rewrite F in Z.
 assert (Y:good d st 10 (op (r 0%nat)) (merged st q)).
 { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ W0 ltac:(lia) Z
      (LoadAddress.combine _ _ 3 7 _ _ 0 _ ltac:(lia) ltac:(lia) _ _) _).
   - split;[lia|reflexivity].
   - apply (LoadAddress.combine _ _ 1 6);try lia;apply (fragment _ _ H);try lia;exact B.
   - apply (LoadAddress.combine _ _ 1 9);try lia.
     + exact (StqWrite.full _ _ H (pin (r 1%nat)) 1 ltac:(lia) (width_ok _ _ _ W1)).
     + apply (LoadAddress.combine _ _ 2 7);try lia.
       * apply (LoadAddress.combine _ _ 1 1);try lia.
         -- exact (StqWrite.full _ _ H (pin (r 2%nat)) 1 ltac:(lia) (width_ok _ _ _ W2)).
         -- exact (StqWrite.full _ _ H (pin (r 3%nat)) 1 ltac:(lia) (width_ok _ _ _ W3)).
       * apply (LoadAddress.combine _ _ 1 6);try lia.
         -- exact (StqWrite.full _ _ H (pin (regAt q 23)) 1 ltac:(lia) (width_ok _ _ _ W4)).
         -- exact (StqWrite.full _ _ H (pin (regAt q 6)) 6 ltac:(lia) (width_ok _ _ _ W5)). }
 exact (Stq.result _ _ H (pin (r 0%nat)) _ _ _ W0 (proj2 Y)).
Qed.
Definition trigger st q i:=flag st (id (lines q i)).
Definition incoming_second st q:= second st q || (NpcDeepLdFree.deferred st q && vio st q) ||
 trigger st q 8%nat || trigger st q 6%nat.
Definition incoming_vio st q := vio st q || trigger st q 4%nat.
Lemma record init env s p q f o k l x:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> allocated (fst(s p)) q=false ->
 record_b (ResultCheck.cache f) (lines q 0%nat) o (regAt q k)=true ->
 atwidth (lines q 0%nat) 10 -> 0<=o<10 ->
 cut (merged (fst(s p)) q) o 1=val (fst(s p)) l mod 2 ->
 atwidth l 1 -> flag (fst(s p)) (id l)=x ->
 flag (fst(s(S p))) (ff q k)=x.
Proof.
 intros L Q A C W O E R F.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (given _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Q A) as G.
 destruct (fragment d _ H (pin (lines q 0%nat)) 10 o 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W) as [N V].
 pose proof (U _ _ _ (latch _ _ _ _ C) eq_refl eq_refl _ (resize_same d _ 1 _ _ ltac:(lia) N V)) as P.
 cbn [RV.lhs] in P. unfold flag,word at 1. rewrite <-at_mark,P.
 change (cut (val (fst(s p)) (lines q 0%nat)) o 1=?1=x).
 rewrite G,E. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ R)) as B.
 rewrite Z.mod_small by exact B. exact F.
Qed.
Lemma step init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> allocated (fst(s p)) q=false ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 second after q=incoming_second st q /\ vio after q=incoming_vio st q.
Proof.
 intros L Q A st after.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (correct q Q) as X. unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff,Z.eqb_eq in X.
 destruct X as [[[[R S0] [[[[[W0 W1] W2] W3] W4] W5]] [[[[V1 V2] V3] V4] V5]] [[[[T1 T2] T3] T4] T5]].
 pose proof (ReadZero.width_of _ _ _ (drive_ok _ _ _ _ W0)) as W.
 pose proof (tap_bit d st H _ _ _ (width_ok _ _ _ T4)) as B.
 assert (D: PhysicalGuard.read d st (id (regAt q 17)) (second st q)).
 { apply (tap_bit d st H _ (ReadZero.page (regAt q 17)) (idx (regAt q 17))). unfold located. rewrite (latch _ _ _ _ R). auto. }
 assert (F: PhysicalGuard.read d st (id (regAt q 22)) (vio st q)).
 { apply (tap_bit d st H _ (ReadZero.page (regAt q 22)) (idx (regAt q 22))). unfold located. rewrite (latch _ _ _ _ S0). auto. }
 pose proof (logical d st H _ _ _ _ _ (drive_ok _ _ _ _ V5) B F) as G.
 pose proof (logical_or d st _ _ _ _ _ H (drive_ok _ _ _ _ V4) D G) as Y.
 pose proof (logical_or d st _ _ _ _ _ H (drive_ok _ _ _ _ V3) Y
   (tap_bit d st H _ _ _ (width_ok _ _ _ T3))) as Y1.
 pose proof (logical_or d st _ _ _ _ _ H (drive_ok _ _ _ _ V2) Y1
   (tap_bit d st H _ _ _ (width_ok _ _ _ T2))) as Y2.
 pose proof (logical_or d st _ _ _ _ _ H (drive_ok _ _ _ _ V1) F
   (tap_bit d st H _ _ _ (width_ok _ _ _ T1))) as Z0.
 rewrite T5 in Y2.
 split.
 - exact (record _ _ _ _ _ _ _ _ _ _ L Q A R W ltac:(lia) (field7 st q)
   (width_ok _ _ _ W3) (ReadRoute.bit_value _ _ _ _ Y2)).
 - exact (record _ _ _ _ _ _ _ _ _ _ L Q A S0 W ltac:(lia) (field8 st q)
   (width_ok _ _ _ W2) (ReadRoute.bit_value _ _ _ _ Z0)).
Qed.
End NpcDeepLdIqLsuSticky.
