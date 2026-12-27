From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutExLoadAgSelect.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdRotate
 HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqRpPass HumaDutNpcDeepLdIqRpPrefix.
Module NpcDeepLdIqRpSelect.
Import ReadZero NpcDeepLdGate NpcDeepLdIqRpPass.
Definition accept st j := Z.testbit (word st (nth j [157145;157226;157307;157388] 0)) 63=true.
Definition addr st j := word st (nth j [157515;157518;157522;157527] 0).
Local Opaque route NpcDeepLdState.route NpcDeepLdRotate.bank.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selects j:(j<4)%nat -> accept st j -> active st j.
Proof. intro J. do 4 (destruct j;[exact (fun h=>h)|]);lia. Qed.
Lemma address j:(j<4)%nat -> addr st j = (index st j+NpcDeepLdRotate.head st) mod 64.
Proof.
 intro J. rewrite <-(addr_eq _ _ H _ J). do 4 (destruct j;[reflexivity|]);lia.
Qed.
Lemma ranked j:(j<4)%nat -> accept st j -> 0<=index st j<64 /\
 Z.testbit (word st 157138) (index st j)=true.
Proof.
 intros J A. destruct (NpcDeepLdIqRpPrefix.scheduled _ _ H j J (selects _ J A)) as [V W].
 exact (conj V (proj1 (before _ _ H j _ J V W))).
Qed.
Lemma distinct j l: (j<4)%nat -> (l<4)%nat -> accept st j -> accept st l -> addr st j=addr st l -> j=l.
Proof.
 intros J L A B E. rewrite (address _ J),(address _ L) in E.
 pose proof (proj1 (ranked j J A)) as X. pose proof (proj1 (ranked l L B)) as Y.
 pose proof (Z.div_mod (index st j+NpcDeepLdRotate.head st) 64 ltac:(lia)) as D.
 pose proof (Z.div_mod (index st l+NpcDeepLdRotate.head st) 64 ltac:(lia)) as D'.
 assert (T:index st j=index st l) by lia.
 destruct (Nat.lt_trichotomy j l) as [U|[U|U]];[|exact U|].
 - exact (False_rect _ (unique _ _ H l j ltac:(lia) (selects _ L B) (selects _ J A) T)).
 - exact (False_rect _ (unique _ _ H j l ltac:(lia) (selects _ J A) (selects _ L B) (eq_sym T))).
Qed.
Lemma state q : 0<=q<64 -> Z.testbit (ArbBus.val st NpcDeepLdRotate.bank) q=true ->
 word st (LdOwnerRead.ff q 24)=5 /\ flag st (id (ok (route q)))=true.
Proof.
 intros Q X.
 destruct (valid q Q) as (F&C&_&W&_&_&_&_&_&_&R&D&N&_).
 pose proof (ArbBus.slice _ _ _ q 1 _ H NpcDeepLdRotate.valid ltac:(lia)
   ltac:(lia) ltac:(rewrite NpcDeepLdRotate.width;lia) F) as V.
 rewrite <-Reclaim.extract in X by lia.
 change (bitSlice (ArbBus.val st NpcDeepLdRotate.bank) q (q+1)=word st (id (ready (route q)))) in V.
 rewrite V in X. change (flag st (id (ready (route q)))=true) in X.
 pose proof (ExLoadAgSelect.equal _ _ H (let z:=rdy_eq (route q) in Stq.Pin (id z) (ReadZero.page z) (idx z)) 4 (op (current (route q))) (RV.lit 4 5) (word st (id (current (route q)))) 5 D
   (PhysicalPc.get _ _ H _ _ _ _ W) ltac:(split;[lia|reflexivity])) as E.
 change (PhysicalGuard.read d st (id (rdy_eq (route q))) (word st (id (current (route q)))=?5)) in E.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ R E
   (tap_bit _ _ H _ _ _ (width_of _ _ _ N)))),andb_true_iff,Z.eqb_eq,C in X. exact X.
Qed.
Lemma ready j:(j<4)%nat -> accept st j -> 0<=addr st j<64 /\ word st (LdOwnerRead.ff (addr st j) 24)=5.
Proof.
 intros J A. destruct (ranked j J A) as [I X]. rewrite (NpcDeepLdRotate.rotate _ _ H _ I),<-(address _ J) in X.
 assert (Q:0<=addr st j<64) by (rewrite (address _ J);apply Z.mod_pos_bound;lia).
 exact (conj Q (proj1 (state _ Q X))).
Qed.
End Circuit.
End NpcDeepLdIqRpSelect.
