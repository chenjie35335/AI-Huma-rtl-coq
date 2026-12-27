From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
Module ExDivSign.
Import ExDiv.
Record path := Path {
 q : link; r : link; nq : link; nr : link; is_rem : link; is_half : link;
 minusq : link; minusr : link; quo : link; rmd : link;
 full : link; half : link; result : link; divisor:link; rob:link; dest:link; we:link }.
Definition value32 st k := word st (id k).
Definition sel st k := flag st (id k).
Definition saved st p := DC.Payload (value32 st (rob p), value32 st (dest p), sel st (we p))
 (value32 st (divisor p)) (sel st (is_rem p)) (sel st (nr p)) (sel st (nq p)).
Definition data st p := (value32 st (r p),value32 st (q p)).
Definition project st c p := state st c (saved st p) (data st p).
Definition direct l w := Tap (id l) w None (page l) (idx l).
Definition high h := ArbBus.Wire 1 (t h 16 15).
Definition twice b := ArbBus.Cat b b.
Definition sext h :=
 let a:=high h in let b:=twice a in let f:=twice b in let e:=twice f in
 ArbBus.Cat a (ArbBus.Cat e (ArbBus.Cat f (ArbBus.Cat b (ArbBus.Cat a (ArbBus.Wire 16 (direct h 16)))))).
Definition valid p :=
 atwidth (q p) 32 /\ atwidth (r p) 32 /\ atwidth (nq p) 1 /\ atwidth (nr p) 1 /\
 atwidth (is_rem p) 1 /\ atwidth (is_half p) 1 /\
 drives (minusq p) 32 (VExprBinOp VBinSub (RV.lit 32 0) (op (q p))) /\
 drives (minusr p) 32 (VExprBinOp VBinSub (RV.lit 32 0) (op (r p))) /\
 drives (quo p) 32 (VExprCond (op (nq p)) (op (minusq p)) (op (q p))) /\
 drives (rmd p) 32 (VExprCond (op (nr p)) (op (minusr p)) (op (r p))) /\
 drives (full p) 32 (VExprCond (op (is_rem p)) (op (rmd p)) (op (quo p))) /\
 ArbBus.valid (sext (half p)) /\
 drives (result p) 32 (VExprCond (op (is_half p)) (ArbBus.expr (sext (half p))) (op (full p))).
Definition path0 := Path
  (L 236913 849 941)
  (L 236914 849 942)
  (L 236911 849 939)
  (L 236912 849 940)
  (L 236910 849 938)
  (L 236915 849 943)
  (L 56872 8 883)
  (L 56874 8 881)
  (L 56873 32 410)
  (L 56875 32 408)
  (L 56876 94 702)
  (L 56871 94 701)
  (L 56877 104 610)
  (L 236909 849 937)
  (L 236908 849 936)
  (L 236907 849 935)
  (L 236906 849 934).
Lemma checked0 : valid path0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition path1 := Path
  (L 236926 849 954)
  (L 236927 849 955)
  (L 236924 849 952)
  (L 236925 849 953)
  (L 236923 849 951)
  (L 236928 849 956)
  (L 56951 8 889)
  (L 56953 8 887)
  (L 56952 32 416)
  (L 56954 32 414)
  (L 56955 94 704)
  (L 56950 94 703)
  (L 56956 104 611)
  (L 236922 849 950)
  (L 236921 849 949)
  (L 236920 849 948)
  (L 236919 849 947).
Lemma checked1 : valid path1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma signed k n m v :
 atwidth k 32 -> atwidth n 1 ->
 drives m 32 (VExprBinOp VBinSub (RV.lit 32 0) (op k)) ->
 drives v 32 (VExprCond (op n) (op m) (op k)) ->
 Select.good d st 32 (op v) (Divider.fix_sign (sel st n) (value32 st k)).
Proof.
 intros K N M V.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as A. destruct A as [B R].
 set (x:=word st (id k)) in *.
 assert (S:Select.good d st 32 (op m) ((0-x) mod 2^32)).
 { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ M).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. rewrite R.
   change (value 32 (Z.land (((0-x mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 ((0-x) mod 2^32)).
   rewrite (Z.mod_small _ _ B), Z.land_ones, !Z.mod_mod by lia;reflexivity. }
 unfold Divider.fix_sign,sel,value32,Divider.radix. fold x.
 rewrite (Z.mod_small x 4294967296 B).
 exact (mux _ _ H _ _ _ 32 _ _ _ _ _ _ V ltac:(lia) (tap_bit _ _ H _ _ _ N) S (conj B R)).
Qed.
Theorem output_value c p : valid p -> sel st (is_half p) = false ->
 value32 st (result p) = DC.answer (project st c p).
Proof.
 intros (Q & R & NQ & NR & I & J & MQ & MR & VQ & VR & F & W & T) S.
 pose proof (signed _ _ _ _ Q NQ MQ VQ) as X.
 pose proof (signed _ _ _ _ R NR MR VR) as Y.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ F ltac:(lia) (tap_bit _ _ H _ _ _ I) Y X) as G.
 pose proof (mux _ _ H _ _ _ 32 _ _ _ _ _ _ T ltac:(lia) (tap_bit _ _ H _ _ _ J)
    (ArbBus.evaluate _ _ _ H W) G) as E.
 unfold sel in S. rewrite S in E. destruct E as [_ E].
 change (rd d st (id (result p))=value 32 (DC.answer (project st c p))) in E.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ T))) in E.
 unfold value32,word. rewrite E. reflexivity.
Qed.
End Circuit.
End ExDivSign.
