From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.

From Huma Require Import HumaDutNpcDeepStaTlbMask HumaDutNpcDeepStaTlbMemory
 HumaDutNpcDeepStaTlbRows HumaDutResult HumaDutCapture HumaNative.

Module NpcDeepStaTlbForm.
Import NpcDeepStaTlbMemory.
Definition fresh:=Tap 284384 122 (Some 1) 807 378.
Definition pos q o:=NpcDeepStaTlbMask.start q+o.
Definition target q r w:=port (NpcDeepStaTlbRows.tag q+r) w.
Definition source q o:=Tap 295591 3840 (Some (pos q o)) 807 438.
Definition layout q r o w:=
 ArbBus.field entries (pos q o) w=Some (Some (target q r w)) /\
 ArbBus.field fan (NpcDeepStaTlbMask.start q) 60=Some (Some fresh) /\
 Capture.ff w (target q r w) (source q o).
Definition check f q r o w:=
 let a:=target q r w in let t:=source q o in
 (if NpcBankCheck.field_eq (ArbBus.field entries (pos q o) w) (Some (Some a)) then true else false) &&
 (if NpcBankCheck.field_eq (ArbBus.field fan (NpcDeepStaTlbMask.start q) 60) (Some (Some fresh)) then true else false) &&
 ResultCheck.atw_b f (Result.P 295591 807 438) 3840 &&
 (0 <? w) && (0 <=? pos q o) && (pos q o+Capture.len w t<=?3840) &&
 match f (Bus.page a) (Bus.index a) with
 | Some (RV.Eqn j u true None x) =>
    (j =? Bus.key a) && (u =? w) && ResultCheck.same x (RV.resize w (Capture.rhs w t))
 | _ => false end.
Lemma sound m q r o w:check (ResultCheck.cache m) q r o w=true -> layout q r o w.
Proof.
 unfold check. rewrite !andb_true_iff,?Z.leb_le,?Z.ltb_lt.
 intros [[[[[[A B] F] W] G] H] I].
 destruct (NpcBankCheck.field_eq _ _) as [J|];try discriminate.
 destruct (NpcBankCheck.field_eq _ _) as [K|];try discriminate.
 refine (conj J (conj K _)).
 unfold Capture.ff. split.
 - unfold target,port. destruct (_<?_);reflexivity.
 - split;[exact W|]. split.
   + exact (conj (ResultCheck.atw_ok _ _ _ F) (conj G (conj H (eq_refl : 3840 < 2^32)))).
   + rewrite ResultCheck.cache_ok in I.
     destruct (row_at cells _ _) as [[j u [] [b|] x]|];try discriminate.
     rewrite !andb_true_iff,!Z.eqb_eq in I. destruct I as [[-> ->] X].
     now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition run f n:=let q:=Z.of_nat n in check f q 0 28 1 && check f q 2 8 20 && check f q 1 0 8.
Lemma verified:forallb (run (ResultCheck.cache pages)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque check.
Lemma cert q:0<=q<64 -> layout q 0 28 1 /\ layout q 2 8 20 /\ layout q 1 0 8.
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T.
 unfold run in T. rewrite Z2Nat.id,!andb_true_iff in T by lia. destruct T as [[A B] C].
 exact (conj (sound _ _ _ _ _ A) (conj (sound _ _ _ _ _ B) (sound _ _ _ _ _ C))).
Qed.
End NpcDeepStaTlbForm.
