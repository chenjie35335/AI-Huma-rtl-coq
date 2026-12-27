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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
Module PipelineDataCompare.
Import NativeStore NpcBankCheck HumaNative.
Definition position f (p j:nat):=match f p j with
 | Some e => L (RV.lhs e) p j | None=>L 0 0 0 end.
Definition base f (i:nat) (q:Z) (lst:list (nat*nat)):=let z:=nth i lst (0,0)%nat in position f (fst z) (snd z+Z.to_nat q)%nat.
Record pins:=Pins {first:link;cond1:link;second:link;cond2:link;asid:link;super:link;lower:link}.
Definition bundle f i q:=let twice:=q+q in
 let hi:=base f i twice [(541,203);(541,567);(542,150);(542,509);(512,245);(512,536);(512,827)]%nat in
 Pins (if Nat.ltb i 4 then NpcDeepLoadTlbResident.line f i q else NpcDeepStaTlbResident.line f (i-4)%nat q)
 hi (base f i q [(565,59);(566,37);(566,451);(566,866);(518,213);(518,302);(518,391)]%nat)
 (base f i q [(552,1);(555,1);(557,152);(560,152);(514,283);(515,4);(516,4)]%nat)
 (position f 42%nat (290+Z.to_nat q)%nat) (position f 11%nat (77+Z.to_nat twice)%nat)
 (position f (ReadZero.page hi) (idx hi-1)%nat).
Definition request i q:=if Nat.ltb i 4 then NpcDeepLoadTlbResident.request i q else NpcDeepStaTlbResident.request (i-4)%nat q.
Definition field_l q off:=let k:=NpcDeepStaTlbRows.tag q-1 in let x:=NpcDeepStaTlbMemory.port k 20 in
 Tap k 20 (Some off) (Bus.page x) (Bus.index x).
Definition field_r i off:=let x:=NpcDeepStaTlbSource.vpn (NpcDeepStaTlbSource.port i) in
 Tap (key x) (size x) (Some (match Bus.offset x with Some z=>z+off|_=>off end)) (Bus.page x) (Bus.index x).
Definition tagbit q:=let k:=NpcDeepStaTlbRows.tag q-2 in let x:=NpcDeepStaTlbMemory.port k 1 in L k (Bus.page x) (Bus.index x).
Definition cmp i q off:=VExprBinOp VBinNEq (tap_expr 10 (field_l q off)) (tap_expr 10 (field_r i off)).
Definition level q:= VExprBinOp VBinGe (Select.sign (RV.lit 32 0))
 (Select.sign (join 32 1 (RV.lit 31 0) (op (tagbit q)))).
Definition gate a b:=VExprCond (op a) (RV.lit 1 0) (op b).
Definition wrap a b:=VExprBinOp VBinGe (Select.sign a) (Select.sign b).
Definition signed_b f l a b:=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k n false None (VExprBinOp VBinBAnd (VExprCast u (VExprBinOp VBinGe
    (VExprSystemTfCall VSystemTfSigned [v]) (VExprSystemTfCall VSystemTfSigned [w]))) y)) =>
  (k=?id l) && (n=?1) && ResultCheck.same u (RV.num 1) && ResultCheck.same v a &&
  ResultCheck.same w b && ResultCheck.same y (RV.lit 1 1)
 | _=>false end.
Lemma signed_ok m l a b: signed_b (ResultCheck.cache m) l a b=true -> drives l 1 (wrap a b).
Proof.
 unfold signed_b,drives. rewrite ResultCheck.cache_ok.
 destruct (row_at cells _ _) as [[k n [] [z|] x]|] eqn:Row;try discriminate.
 repeat match goal with
 | |- context[match ?e with _=>_ end]=>destruct e;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[-> ->] T] V] W] Y].
 rewrite (ResultCheck.sound _ _ T),(ResultCheck.sound _ _ V),(ResultCheck.sound _ _ W),(ResultCheck.sound _ _ Y)  . reflexivity.
Qed.
Definition verify f i q:=let r:=bundle f i q in
 drive f (request i q) 1 (la (tap_expr 1 (t (L 236228 849 256) 64 q)) (op (first r))) &&
 drive f (first r) 1 (gate (cond1 r) (second r)) &&
 drive f (cond1 r) 1 (cmp i q 10) &&
 drive f (second r) 1 (gate (cond2 r) (asid r)) &&
 drive f (cond2 r) 1 (la (op (super r)) (op (lower r))) &&
 signed_b f (super r) (RV.lit 32 0) (join 32 1 (RV.lit 31 0) (op (tagbit q))) && drive f (lower r) 1 (cmp i q 0) &&
 widthb f (asid r) 1 && widthb f (tagbit q) 1 &&
 let x:=field_l q 0 in ResultCheck.atw_b f (Result.P (key x) (Bus.page x) (Bus.index x)) 20.
Definition db:=Eval vm_compute in map (fun p=>existsb (Nat.eqb p)
 [11;42;512;514;515;516;518;520;521;522;541;542;552;555;557;560;565;566;568;569;570;571;848;849]%nat) (seq 0 850).
Definition test f i:=forallb (fun n=>verify f i (Z.of_nat n)) (seq 0 64).
Lemma all:forallb (test (ResultCheck.cache db)) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineDataCompare.
