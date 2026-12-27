From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadMux HumaDutExLoadResponse.
Module NpcDeepLdIqLsuHasData.
Import ArbBus ExLoadMux.
Definition hd:=L 245612 855 761.
Definition path (i:nat) := match i with
 | 14%nat => (L 94261 525 63,L 245572 855 721,L 94272 12 419,L 94273 526 797)
 | 15%nat => (L 94286 525 133,L 245583 855 732,L 94298 12 430,L 94299 526 931)
 | 16%nat => (L 94312 525 139,L 245594 855 743,L 94323 12 441,L 94324 526 937)
 | _ => (L 94337 525 145,L 245605 855 754,L 94349 12 452,L 94350 526 943)
 end.
Definition pin i:=direct (snd (path i)) 1.
Definition status i:=id (snd (fst (fst (path i)))).
Definition selected i:=id (fst (fst (fst (path i)))).
Definition supply:=Cat (Cat (Wire 1 (pin 17)) (Wire 1 (pin 16))) (Cat (Wire 1 (pin 15)) (Wire 1 (pin 14))).
Lemma valid:ArbBus.valid supply.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition layout i:=let ' (((a,v),f),b):=path i in
 atwidth a 1 /\ atwidth v 2 /\ drives f 1 (VExprBinOp VBinNEq (op v) (RV.lit 2 2)) /\
 drives b 1 (VExprCond (op a) (op f) (RV.lit 1 1)).
Lemma verify i:(14<=i<18)%nat -> layout i /\ ArbBus.field supply (Z.of_nat i - 14) 1=Some (Some (pin i)).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma next init env s j:DutTrace.legal init env s (S j) ->
 word (fst(s(S j))) 245612=val (fst(s j)) supply.
Proof.
 intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (evaluate _ _ _ H valid) as [B V].
 assert (R:row_at cells 855 761=Some (RV.Eqn 245612 4 true None (RV.resize 4 (expr supply)))) by (vm_compute;reflexivity).
 pose proof (U _ _ _ R eq_refl eq_refl _ (Pack.resize_same _ _ 4 _ _ ltac:(lia) B V)) as X. cbn [RV.lhs] in X. unfold word. rewrite X. reflexivity.
Qed.
Lemma driven d st i:observed d st -> layout i ->
 pick st 1 (pin i)=Z.b2z (negb (flag st (selected i) && (word st (status i)=?2))).
Proof.
 intros H W. unfold layout in W. unfold pin,status,selected. destruct (path i) as [[[a v] f] b].
 destruct W as (A&B&D&E).
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [X V].
 set (x:=word st (id v)) in *.
 assert (Y:PhysicalGuard.read d st (id f) (negb (x=?2))).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
   change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^2) =? 2)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (negb (x =? 2)))).
   rewrite (Z.mod_small _ _ X). destruct (x =? 2); reflexivity. }
 cbn [pick direct key offset fst snd].
 rewrite (ExLoadResponse.conditional _ _ H b 1 _ _ _ _ (Z.b2z (negb (x=?2))) 1
   ltac:(lia) E (tap_bit _ _ H _ _ _ A) (conj (A:=0<=Z.b2z (negb (x=?2))<2^1) ltac:(destruct (x=?2);cbn;lia) Y)
   ltac:(split;[lia|reflexivity])).
 destruct (flag _ _);reflexivity.
Qed.
Theorem sampled init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 pick (fst(s(S j))) 1 (t hd 4 (Z.of_nat i-14))=
 Z.b2z (negb (flag (fst(s j)) (selected i) && (word (fst(s j)) (status i)=?2))).
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (verify _ I) as [A B].
 cbn [pick t hd key offset id]. fold (StqWrite.cut (word (fst(s(S j))) 245612) (Z.of_nat i-14) 1).
 rewrite (next _ _ _ _ L),(ArbBus.slice _ _ _ (Z.of_nat i-14) 1 _ H valid ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat i-14+1<=4);lia) B). exact (driven _ _ _ H A).
Qed.
End NpcDeepLdIqLsuHasData.
