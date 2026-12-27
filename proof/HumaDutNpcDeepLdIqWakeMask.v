From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutLoadCore HumaDutReadRoute.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqActive HumaDutNpcDeepLdIqWakePins HumaDutNpcDeepLdIqWakeEdge HumaDutPc HumaDutStqWrite.
Module NpcDeepLdIqWakeMask.
Import NpcDeepLdIqWakePins NpcDeepLdIqWakeEdge MatchTree MatchExtract MatchFtqBus.
Definition pins (b:bool) l:=if b then (7+l)%nat else l.
Definition request b l:=nth (pins b l) [(pt 17126 744 892);(pt 17139 744 895);(pt 17151 744 962);(pt 17164 744 965);(pt 17177 744 968);(pt 17190 744 971);(pt 17203 744 974);(pt 17131 744 893);(pt 17143 744 896);(pt 17156 744 963);(pt 17168 744 966);(pt 17181 744 969);(pt 17194 744 972);(pt 17207 744 975)] (pt 0 0 0).
Definition pack b:=let f:=fun j=>Field 1 (GprIqLayout.full (request b j) 1) in
 Cat (Cat (f 6%nat) (Cat (f 5%nat) (f 4%nat))) (Cat (Cat (f 3%nat) (f 2%nat)) (Cat (f 1%nat) (f O))).
Definition wires (b:bool) i:=nth (if b then (64+i)%nat else i) [(pt 17285 768 701);(pt 17359 768 706);(pt 17433 768 711);(pt 17508 768 716);(pt 17582 769 1);(pt 17655 769 6);(pt 17730 769 11);(pt 17804 769 16);(pt 17878 769 21);(pt 17952 769 26);(pt 18026 769 31);(pt 18101 769 36);(pt 18174 769 41);(pt 18248 769 46);(pt 18322 770 1);(pt 18395 770 6);(pt 18469 770 11);(pt 18543 770 16);(pt 18618 770 21);(pt 18693 770 26);(pt 18766 770 31);(pt 18840 770 36);(pt 18916 770 41);(pt 18993 770 46);(pt 19068 771 1);(pt 19144 771 6);(pt 19220 771 11);(pt 19296 771 16);(pt 19372 771 21);(pt 19446 771 26);(pt 19521 771 31);(pt 19595 771 36);(pt 19669 771 41);(pt 19743 771 46);(pt 19818 772 1);(pt 19892 772 6);(pt 19965 772 11);(pt 20040 772 16);(pt 20114 772 21);(pt 20188 772 26);(pt 20264 772 31);(pt 20338 772 36);(pt 20412 772 41);(pt 20485 772 46);(pt 20559 773 1);(pt 20633 773 6);(pt 20706 773 11);(pt 20780 773 16);(pt 20854 773 21);(pt 20930 773 26);(pt 21008 773 31);(pt 21083 773 36);(pt 21159 773 41);(pt 21236 773 46);(pt 21311 774 1);(pt 21387 774 6);(pt 21461 774 11);(pt 21536 774 16);(pt 21609 774 21);(pt 21684 774 26);(pt 21759 774 31);(pt 21833 774 36);(pt 21907 774 41);(pt 21980 774 46);(pt 17291 768 702);(pt 17365 768 707);(pt 17440 768 712);(pt 17514 768 717);(pt 17588 769 2);(pt 17661 769 7);(pt 17736 769 12);(pt 17811 769 17);(pt 17884 769 22);(pt 17958 769 27);(pt 18032 769 32);(pt 18107 769 37);(pt 18181 769 42);(pt 18254 769 47);(pt 18328 770 2);(pt 18401 770 7);(pt 18475 770 12);(pt 18550 770 17);(pt 18624 770 22);(pt 18699 770 27);(pt 18772 770 32);(pt 18846 770 37);(pt 18923 770 42);(pt 18999 770 47);(pt 19074 771 2);(pt 19150 771 7);(pt 19227 771 12);(pt 19303 771 17);(pt 19378 771 22);(pt 19452 771 27);(pt 19527 771 32);(pt 19601 771 37);(pt 19675 771 42);(pt 19750 771 47);(pt 19824 772 2);(pt 19898 772 7);(pt 19971 772 12);(pt 20046 772 17);(pt 20121 772 22);(pt 20194 772 27);(pt 20270 772 32);(pt 20344 772 37);(pt 20418 772 42);(pt 20492 772 47);(pt 20565 773 2);(pt 20639 773 7);(pt 20712 773 12);(pt 20786 773 17);(pt 20861 773 22);(pt 20936 773 27);(pt 21014 773 32);(pt 21089 773 37);(pt 21166 773 42);(pt 21242 773 47);(pt 21317 774 2);(pt 21393 774 7);(pt 21467 774 12);(pt 21542 774 17);(pt 21616 774 22);(pt 21690 774 27);(pt 21765 774 32);(pt 21839 774 37);(pt 21913 774 42);(pt 21988 774 47)] (pt 0 0 0).
Definition test f b i:=
 StqFastTypeQBDMask.drives_b f (wires b i) 7 (VExprBinOp VBinBAnd (expr (GprIqActive.bus i)) (expr (pack b))) &&
 StqFastTypeQBDMask.drives_b f (birth (line b i)) 1 (VExprUniOp VUniOr (op (wires b i))).
Lemma cert:let f:=WbRobMask.cache [768;769;770;771;772;773;774;775]%nat in
 forallb (fun i=>test f false i && test f true i) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma valid b:well (pack b).
Proof. apply (MatchExtract.checked [744]%nat). destruct b;vm_compute;reflexivity. Qed.
Lemma get d st b l: observed d st -> (l<7)%nat ->
 Z.testbit (MatchTree.contents st (pack b)) (Z.of_nat l)=flag st (id (request b l)).
Proof.
 intros H U. rewrite <- Reclaim.extract by lia.
 change ((cut (MatchTree.contents st (pack b)) (Z.of_nat l) 1=?1)=flag st (id (request b l))).
 assert (D:seek (pack b) (Z.of_nat l) 1=Some (id (request b l),0)).
 { do 7 (destruct l;[reflexivity|]);lia. }
 rewrite (extract st (pack b) (Z.of_nat l) 1 (id (request b l)) 0 (valid b) ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat l+1<=7);lia) D).
 assert (A:atwidth (request b l) 1).
 { do 7 (destruct l;[destruct b;vm_compute;auto|]);lia. }
 unfold cut. rewrite StqWrite.cut_zero by lia. rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ A))). reflexivity.
Qed.
Lemma chosen d st i b l: observed d st -> (i<64)%nat -> (l<7)%nat ->
 pick st 1 (GprIqLayout.put i l)=1 -> incoming b st i=false -> flag st (id (request b l))=false.
Proof.
 intros H I L0 A Z.
 pose proof (proj2 (in_seq 64 0 i) ltac:(lia)) as K.
 pose proof (MatchExtract.checked _ _ (proj1 (forallb_forall _ _) GprIqActive.valid _ K)) as V.
 pose proof (proj1 (forallb_forall _ _) cert _ K) as T. apply andb_true_iff in T.
 assert (P:test (WbRobMask.cache [768;769;770;771;772;773;774;775]%nat) b i=true) by (destruct b;tauto).
 unfold test in P. apply andb_true_iff in P as [D E]. apply StqFastTypeQBDMask.drives_ok in D,E.
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 7 ltac:(lia) _ _ _ _ (evaluate _ _ _ H V) (evaluate _ _ _ H (valid b)))) as [N Y].
 set (x:=Z.land (MatchTree.contents st (GprIqActive.bus i)) (MatchTree.contents st (pack b))) in *.
 assert (G:PhysicalGuard.read d st (id (birth (line b i))) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op in *. cbn [evalExpr] in Y |- *.
   rewrite Y. change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^7)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
   rewrite (Z.mod_small _ _ N). destruct (x=?0);reflexivity. }
 unfold incoming in Z. rewrite (ReadRoute.bit_value _ _ _ _ G),negb_false_iff,Z.eqb_eq in Z.
 pose proof (f_equal (fun x=>Z.testbit x (Z.of_nat l)) Z) as W. cbv beta in W. unfold x in W.
 rewrite Z.land_spec,Z.bits_0,(get _ _ _ _ H L0),<- Reclaim.extract in W by lia.
 pose proof (extract st _ (Z.of_nat l) 1 _ _ V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat l+1<=7);lia) (GprIqActive.member i l L0)) as M.
 change (cut (MatchTree.contents st (GprIqActive.bus i)) (Z.of_nat l) 1=pick st 1 (GprIqLayout.put i l)) in M.
 unfold cut,StqWrite.cut in M. rewrite M,A in W. exact W.
Qed.
End NpcDeepLdIqWakeMask.
