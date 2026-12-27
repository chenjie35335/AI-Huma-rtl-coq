From Huma Require Import HumaDutStore.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
From Huma Require Import HumaDutPipelineDrobCanon HumaDutNpcDeepStaTlbMux HumaDutExLoadResponse HumaDutLoadAddress HumaDutReclaim
 HumaDutPtwNextDPaths HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaResult HumaDutArbKill HumaDutNpcDeepLoadTlbChannel.
Module PipelineDrobPulse.
Import NativeStore PtwDPaths.
Record pins:=Row {fire:link; hit:link; pf:link; g:link; h:link; ok:link; a:link; b:link; eqn:link;
 hi:link; lo:link; off:link; mid:link; z:link; pre:link; nc:link; code:link; req:link}.
Definition table:=[
 Row (L 15497 792 297) (L 95947 791 187) (L 95949 791 189) (L 95948 541 337) (L 95945 788 508) (L 95941 565 129) (L 90607 552 70) (L 95940 541 336) (L 95944 788 68) (L 288326 788 12) (L 288479 788 11) (L 90571 565 128) (L 288478 787 914) (L 370836 3 1664) (L 288477 787 867) (L 90572 568 580) (L 288351 787 822) (L 282340 539 857);
 Row (L 69711 792 502) (L 95965 791 521) (L 95967 791 523) (L 95966 541 698) (L 95964 789 254) (L 95960 566 104) (L 91156 555 68) (L 95959 541 697) (L 95963 788 235) (L 287035 788 49) (L 287188 788 48) (L 91119 566 103) (L 287187 787 948) (L 370227 3 1055) (L 287185 787 901) (L 91120 568 809) (L 287060 787 855) (L 282322 539 858);
 Row (L 110138 792 635) (L 95984 791 847) (L 95986 791 849) (L 95985 542 281) (L 95983 790 212) (L 95979 566 518) (L 91694 557 219) (L 95978 542 280) (L 95982 788 368) (L 286477 788 55) (L 286630 788 54) (L 91660 566 517) (L 286629 788 2) (L 369947 3 775) (L 286628 787 904) (L 91661 569 34) (L 286501 787 857) (L 282306 539 859);
 Row (L 154349 794 860) (L 96003 794 807) (L 96005 794 809) (L 96004 542 640) (L 96002 794 757) (L 95998 566 932) (L 92224 560 219) (L 95997 542 639) (L 96001 794 739) (L 285859 794 721) (L 286010 794 720) (L 92189 566 931) (L 286009 794 703) (L 369648 3 476) (L 286007 794 489) (L 92190 569 233) (L 285883 794 267) (L 282287 539 860);
 Row (L 189260 801 448) (L 96045 801 396) (L 96048 801 397) (L 96046 518 212) (L 96047 801 380) (L 96043 514 281) (L 92772 512 243) (L 96042 512 106) (L 96047 801 380) (L 285276 801 363) (L 285421 801 362) (L 92735 514 280) (L 285420 801 220) (L 369389 3 217) (L 285419 801 14) (L 92736 520 364) (L 285299 800 1001) (L 282259 510 1159);
 Row (L 203177 805 273) (L 96061 805 155) (L 96064 805 156) (L 96062 518 301) (L 96063 805 136) (L 96059 515 2) (L 93304 512 534) (L 96058 512 397) (L 96063 805 136) (L 284745 805 112) (L 284896 805 111) (L 93270 515 1) (L 284895 805 87) (L 369125 2 2252) (L 284894 805 57) (L 93271 520 430) (L 284771 805 19) (L 282248 510 1163);
 Row (L 207992 807 421) (L 96078 807 392) (L 96081 807 393) (L 96079 518 390) (L 96080 807 374) (L 96076 516 2) (L 94045 512 825) (L 96075 512 688) (L 96080 807 374) (L 284241 807 353) (L 284381 807 352) (L 94007 516 1) (L 284380 807 333) (L 368858 2 1985) (L 284379 807 312) (L 94008 520 496) (L 284264 807 290) (L 282237 510 1167)].
Definition row i:=nth i table (hd (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) table).
Definition wiring v:=
 drives (fire v) 1 (VExprBinOp VBinLOr (op (hit v)) (op (pf v))) /\ atwidth (hit v) 1 /\
 drives (pf v) 1 (la (op (g v)) (op (h v))) /\ atwidth (g v) 1 /\ atwidth (h v) 1 /\
 (if id (h v)=?id (eqn v)
 then atwidth (req v) 1 /\ drives (g v) 1 (la (op (req v)) (op (ok v)))
 else drives (h v) 1 (la (op (ok v)) (op (eqn v)))) /\
 drives (ok v) 1 (la (op (a v)) (op (b v))) /\ atwidth (a v) 1 /\ atwidth (b v) 1 /\
 drives (eqn v) 1 (VExprBinOp VBinEq (join 2 1 (op (hi v)) (op (lo v))) (RV.lit 2 2)) /\ atwidth (lo v) 1 /\
 drives (off v) 1 (la (op (a v)) (node 93919)) /\
 drives (hi v) 1 (VExprCond (op (off v)) (RV.lit 1 0) (op (mid v))) /\
 NpcDeepStaTlbMux.bypassed 1 (mid v) (off v) (z v) (pre v) /\
 drives (pre v) 1 (VExprCond (op (nc v)) (RV.lit 1 1) (tap_expr 1 (t (code v) 2 1))) /\
 atwidth (nc v) 1 /\ proper 1 (t (code v) 2 1).
Lemma wires:Forall wiring table.
Proof. do 7 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma canonical d st i:observed d st -> (i<7)%nat -> flag st (id(nc(row i)))=false.
Proof. intros H I. pose proof (PipelineDrobCanon.canonical _ _ _ H I) as F. do 7 (destruct i;[exact F|]);lia. Qed.
Lemma high d st v:observed d st -> atwidth (hi v) 1 -> atwidth (lo v) 1 ->
 drives (eqn v) 1 (VExprBinOp VBinEq (join 2 1 (op (hi v)) (op (lo v))) (RV.lit 2 2)) ->
 flag st (id(eqn v))=true -> flag st (id(hi v))=true.
Proof.
 intros H X Y R F. pose proof (tap_bit _ _ H _ _ _ X) as A. pose proof (tap_bit _ _ H _ _ _ Y) as B.
 destruct (flag st (id(hi v))) eqn:J;[reflexivity|].
 assert (M:PhysicalGuard.read d st (id(eqn v)) false).
 { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read,rd in A,B. rewrite A,B. destruct (flag st (id(lo v)));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ M) in F;discriminate.
Qed.
Lemma pulse d st i:observed d st -> routed d st -> (i<7)%nat ->
 StqStaMode.direct st=false -> let v:=row i in flag st (id (fire v))=true ->
 flag st (id (hit v))=true \/
 (flag st (id (a v))=true /\ flag st (id (off v))=false /\ flag st (id(nc v))=false /\ sense st (id(code v),1)=true).
Proof.
 intros H U I Mode v F.
 assert (W:wiring v) by (apply (proj1 (Forall_forall _ _) wires);apply nth_In;exact I).
 destruct W as (O&X&D&G&J&S&B&A&E&T&Y&L&M&R&P&N&Q).
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O (tap_bit _ _ H _ _ _ X) (tap_bit _ _ H _ _ _ (width_of _ _ _ D)))),
 (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ G) (tap_bit _ _ H _ _ _ J))) in F.
 destruct (orb_prop _ _ F) as [Z0|Z0];[now left|right]. destruct (andb_prop _ _ Z0) as [C K].
 assert (Z1:flag st (id(ok v))=true /\ flag st (id(eqn v))=true).
 { destruct (Z.eqb_spec (id (h v)) (id (eqn v))) as [Id|Ne].
   - destruct S as [V S]. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ S (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))) in C.
     rewrite Id in K. exact (conj (proj2 (andb_prop _ _ C)) K).
   - rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ S (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) (tap_bit _ _ H _ _ _ (width_of _ _ _ T)))) in K.
     exact (andb_prop _ _ K). }
 destruct Z1 as [Active Paid]. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ E))) in Active.
 pose proof (proj1 (andb_prop _ _ Active)) as Act.
 assert (Zero:flag st (id(off v))=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ L (tap_bit _ _ H _ _ _ A) (StqWrite.flagbit _ _ H StqStaBare.bare (proj1 StqStaBare.checked)))).
   rewrite Act,(StqStaResult.bare_eq _ _ H),(StqStaMode.effective_dut _ _ H),Mode. reflexivity. }
 pose proof (canonical _ _ _ H I) as Canon. change (flag st (id(nc v))=false) in Canon.
 split;[exact Act|split;[exact Zero|split;[exact Canon|]]].
 pose proof (high _ _ v H (width_of _ _ _ M) Y T Paid) as One.
 unfold flag in One.
 rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) M (tap_bit _ _ H _ _ _ (width_of _ _ _ L))
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 R)))),Zero,
   (NpcDeepStaTlbMux.pass _ _ H U 1 _ _ _ _ ltac:(lia) R (width_of _ _ _ L) (width_of _ _ _ P) Zero),
   (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) P (tap_bit _ _ H _ _ _ N)
     ltac:(split;[lia|reflexivity]) (good_tap _ _ H 1 _ ltac:(lia) Q)),Canon in One.
 change ((bitSlice (word st (id(code v))) 1 (1+1)=?1)=true) in One. rewrite Reclaim.extract in One by lia. exact One.
Qed.
End PipelineDrobPulse.
