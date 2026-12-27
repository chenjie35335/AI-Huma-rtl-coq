From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge.
From Huma Require Import HumaDutGprPermitPins HumaDutGprPermit.
Import GprPermitTree GprPermitFast.

From Huma Require Import HumaDutGprPositiveBit.

From Huma Require Import HumaDutGprPositiveFields.

From Huma Require Import HumaDutGprOpFlow.
From Huma Require Import HumaDutCsrPathIqFpMask HumaDutGprPermit.
Module StqFastTypeQBWakeCsrFma.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus CsrPathIqFpMask.
Inductive part:=C.
Definition dpos (_:part):=9.
Definition rpos (_:part):=128.
Definition idx (_:part):=3.
Definition length (_:part):=1.
Definition pin (_:part) i:=nth i [L 135197 506 169; L 137691 506 193; L 140185 506 217; L 142722 506 241; L 145272 506 265; L 147800 507 17; L 150297 507 41; L 152785 507 65] (L 0 0 0).
Definition raw e i:=id (pin e i).
Definition dec (_:part) i:=256329+29*Z.of_nat i.
Definition ren (_:part) i:=235532+35*Z.of_nat i.
Lemma allowed3 i : (i<8)%nat -> safe 3 (enhanced i)=true.
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let b:=rename_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 seek (fresh b) (rpos e) w=Some (dec e i,0) /\ seek (stale b) (rpos e) w=Some (ren e i,0) /\
 d_ff i w (dec e i) (off e i) /\ MatchPipeEdge.r_ff w (ren e i) i (rpos e).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition db e st i := slice st (single (dec e i)) (length e).
Definition rb e st i := slice st (single (ren e i)) (length e).
Definition wb e st i := cut (word st (in_key i)) (rpos e) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e i I) as (A & B & C & _ & _ & F & _).
  unfold db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=off e i /\ off e i+length e<=width_of_tree bus) by
      (rewrite width_bus;unfold off,high;destruct e;unfold length,dpos;lia).
    rewrite (extract (fst (s j)) bus (off e i) (length e) (output_key i) (dpos e) checked_bus (proj1 M)
      ltac:(destruct e;unfold length;lia) (proj2 M) A).
    exact (GprOpFlow.stage_value d st (decode_stage i) 178 146 122 177216 (dpos e) (raw e i) (dec e i) (length e) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto))
      ltac:(destruct e;unfold dpos;lia) ltac:(destruct e;unfold length;lia) ltac:(destruct e;unfold length,dpos;lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.
Lemma latchR start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb e (fst (s (S j))) i = wb e (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e _ I) as (_&_&_&_&_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i e :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb e st i =
  if powered (env j) then if take_rename st then db e st i else rb e st i else 0.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&X).
  destruct (layout e i I) as (_&_&_&A&B&_).
  unfold wb,st. rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ X)).
  destruct (powered _);[|destruct e;reflexivity].
  exact (GprOpFlow.stage_value d st (rename_stage i) 212 180 118 223849 (rpos e) (dec e i) (ren e i) (length e) H
    (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I))
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto))
    ltac:(destruct e;unfold rpos;lia) ltac:(destruct e;unfold length;lia) ltac:(destruct e;unfold length,rpos;lia) A B).
Qed.
Lemma circuit i e : (i<8)%nat ->
 drives (pin e i) 1 (VExprBinOp VBinBAnd (op (GprPermitTree.valid (GprPermitPins.port i))) (tap_expr 1 (t (root (enhanced i)) 7 (idx e)))).
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma zero d st i e:observed d st -> (i<8)%nat -> word st (raw e i)=0.
Proof.
 intros H I. assert (R:idx e=3) by (destruct e;reflexivity).
 destruct (CsrPathIqFpMask.vector d st H (idx e) ltac:(lia) _ _ (wired _ I) (allowed3 _ I)) as (z & G & Z).
 rewrite <- (MatchFtqBus.same _ _ _ _ _ G) in Z.
 pose proof (GprPositiveBit.tap d st H _ 7 (idx e) false (GprPositiveFields.fp_w _ (wired _ I)) ltac:(lia) ltac:(lia) Z) as ZERO.
 destruct (GprPermitPins.each _ I) as (_&V&_).
 pose proof (tap_bit _ _ H _ _ _ V) as T.
 assert (Q:PhysicalGuard.read d st (raw e i) false).
 { apply (compute _ _ H _ _ _ _ _ _ (circuit _ e I)).
   unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in T.
   rewrite ZERO,T. destruct (flag _ _);reflexivity. }
 unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Q)). reflexivity.
Qed.
Theorem clear init env s p i : DutTrace.legal init env s (S p) -> (i<8)%nat ->
 flag (fst(s(S p))) (ren C i)=false.
Proof.
 intros L I.
 assert (Z:db C (fst(s(S p))) i=0 /\ rb C (fst(s(S p))) i=0).
 { induction p as [|p IH];rewrite (latchD _ _ _ _ _ _ L I),(latchR _ _ _ _ _ _ L I),(dispatch _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
   - rewrite (GprPermit.reset0 _ _ _ _ L);auto.
   - pose proof (DutEdge.previous _ _ _ _ L) as U. destruct (IH U) as [A B].
     rewrite A,B. destruct (powered _);[|auto]. destruct (take_rename _), (take_decode _);try now auto.
     all:destruct (Frame.at_edge _ _ _ _ U) as [d H];split;[change (cut (word (fst(s(S p))) (raw C i)) 0 1=0);now rewrite (zero _ _ _ _ H I)|reflexivity]. }
 destruct Z as [_ Z]. change (cut (word (fst(s(S p))) (ren C i)) 0 1=0) in Z.
 unfold cut in Z. rewrite StqWrite.cut_zero in Z by lia.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (V:located 848 (891+35*i) (ren C i) 1) by (do 8 (destruct i;[vm_compute;auto|]);lia).
 rewrite Z.mod_small in Z by exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ V)). unfold flag. now rewrite Z.
Qed.
End StqFastTypeQBWakeCsrFma.
