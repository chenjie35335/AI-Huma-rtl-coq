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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutLoadCore HumaDutMatchTree HumaDutStqWrite.
Import LoadLogic MatchTree.
Module MatchDispatch.
(* One tuple from the 212-bit dispatch register. Keep its word and
   FTQ coordinates together through every branch of the bank mux. *)
Record lane := Lane {
  f1:tap; f2:tap; f3:tap; f4:tap; f5:tap; f6:tap; f7:tap; f8:tap; f9:tap; f10:tap; f11:tap; f12:tap; f13:tap; f14:tap; f15:tap; f16:tap; f17:tap; f18:tap; f19:tap; f20:tap; f21:tap}.
Definition layout r :=
  (Cat (Cat (Cat (Cat (Field 32 (f1 r)) (Field 6 (f2 r))) (Cat (Field 6 (f3 r)) (Field 7 (f4 r)))) (Cat (Cat (Field 7 (f5 r)) (Field 1 (f6 r))) (Cat (Field 1 (f7 r)) (Field 1 (f8 r))))) (Cat (Cat (Cat (Cat (Field 6 (f9 r)) (Field 3 (f10 r))) (Cat (Field 1 (f11 r)) (Zero 2))) (Cat (Cat (Field 7 (f12 r)) (Field 32 (f13 r))) (Cat (Field 7 (f14 r)) (Field 1 (f15 r))))) (Cat (Cat (Cat (Field 6 (f16 r)) (Field 1 (f17 r))) (Cat (Field 3 (f18 r)) (Field 1 (f19 r)))) (Cat (Cat (Zero 2) (Field 1 (f20 r))) (Cat (Zero 7) (Field 5 (f21 r))))))).
Definition view z := (StqWrite.cut z 114 32, StqWrite.cut z 79 6, StqWrite.cut z 76 3).
Definition bundle st r := (pick st 32 (f1 r),pick st 6 (f9 r),pick st 3 (f10 r)).
Lemma width r : width_of_tree (layout r) = 146.
Proof. reflexivity. Qed.
Lemma layout_reads d st r : observed d st -> well (layout r) ->
  view (contents st (layout r)) = bundle st r.
Proof.
  intros H T.
  assert (A:proper 32 (f1 r) /\ proper 6 (f9 r) /\ proper 3 (f10 r)).
  { cbn [well layout] in T. tauto. }
  destruct A as [A [B C]].
  pose proof (proj1 (good_tap d st H 32 _ ltac:(lia) A)) as X.
  pose proof (proj1 (good_tap d st H 6 _ ltac:(lia) B)) as Y.
  pose proof (proj1 (good_tap d st H 3 _ ltac:(lia) C)) as Z0.
  unfold view,bundle. cbn [contents width_of_tree layout].
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
  repeat rewrite StqWrite.cut_zero by lia.
  now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y),(Z.mod_small _ _ Z0).
Qed.
Definition lane0 := Lane
 (Tap 235506 32 None 848 865) (Tap 235502 6 None 848 861) (Tap 235523 6 None 848 882) (Tap 235505 7 None 848 864) (Tap 235521 7 None 848 880) (Tap 235520 1 None 848 879) (Tap 235504 1 None 848 863) (Tap 235503 1 None 848 862) (Tap 235508 6 None 848 867) (Tap 235510 3 None 848 869) (Tap 235509 1 None 848 868) (Tap 235512 7 None 848 871) (Tap 235514 32 None 848 873) (Tap 220567 8 (Some 0) 42 137) (Tap 220568 1 None 94 940) (Tap 220349 6 None 129 19) (Tap 220352 1 None 130 465) (Tap 276566 3 None 132 754) (Tap 235522 1 None 848 881) (Tap 235513 1 None 848 872) (Tap 235518 5 None 848 877).
Definition lane1 := Lane
 (Tap 235541 32 None 848 900) (Tap 235537 6 None 848 896) (Tap 235558 6 None 848 917) (Tap 235540 7 None 848 899) (Tap 235556 7 None 848 915) (Tap 235555 1 None 848 914) (Tap 235539 1 None 848 898) (Tap 235538 1 None 848 897) (Tap 235543 6 None 848 902) (Tap 235545 3 None 848 904) (Tap 235544 1 None 848 903) (Tap 235547 7 None 848 906) (Tap 235549 32 None 848 908) (Tap 220571 8 (Some 0) 67 427) (Tap 220573 1 None 102 745) (Tap 220377 6 None 156 967) (Tap 220380 1 None 160 41) (Tap 276502 3 None 132 803) (Tap 235557 1 None 848 916) (Tap 235548 1 None 848 907) (Tap 235553 5 None 848 912).
Definition lane2 := Lane
 (Tap 235576 32 None 848 935) (Tap 235572 6 None 848 931) (Tap 235593 6 None 848 952) (Tap 235575 7 None 848 934) (Tap 235591 7 None 848 950) (Tap 235590 1 None 848 949) (Tap 235574 1 None 848 933) (Tap 235573 1 None 848 932) (Tap 235578 6 None 848 937) (Tap 235580 3 None 848 939) (Tap 235579 1 None 848 938) (Tap 235582 7 None 848 941) (Tap 235584 32 None 848 943) (Tap 220576 8 (Some 0) 102 746) (Tap 220577 1 None 107 149) (Tap 220405 6 None 156 970) (Tap 220409 1 None 160 44) (Tap 276435 3 None 132 810) (Tap 235592 1 None 848 951) (Tap 235583 1 None 848 942) (Tap 235588 5 None 848 947).
Definition lane3 := Lane
 (Tap 235611 32 None 848 970) (Tap 235607 6 None 848 966) (Tap 235628 6 None 848 987) (Tap 235610 7 None 848 969) (Tap 235626 7 None 848 985) (Tap 235625 1 None 848 984) (Tap 235609 1 None 848 968) (Tap 235608 1 None 848 967) (Tap 235613 6 None 848 972) (Tap 235615 3 None 848 974) (Tap 235614 1 None 848 973) (Tap 235617 7 None 848 976) (Tap 235619 32 None 848 978) (Tap 220580 8 (Some 0) 107 150) (Tap 220581 1 None 113 105) (Tap 220434 6 None 156 973) (Tap 220438 1 None 160 47) (Tap 276378 3 None 132 814) (Tap 235627 1 None 848 986) (Tap 235618 1 None 848 977) (Tap 235623 5 None 848 982).
Definition lane4 := Lane
 (Tap 235646 32 None 848 1005) (Tap 235642 6 None 848 1001) (Tap 235663 6 None 848 1022) (Tap 235645 7 None 848 1004) (Tap 235661 7 None 848 1020) (Tap 235660 1 None 848 1019) (Tap 235644 1 None 848 1003) (Tap 235643 1 None 848 1002) (Tap 235648 6 None 848 1007) (Tap 235650 3 None 848 1009) (Tap 235649 1 None 848 1008) (Tap 235652 7 None 848 1011) (Tap 235654 32 None 848 1013) (Tap 220585 8 (Some 0) 113 106) (Tap 220586 1 None 117 560) (Tap 220463 6 None 156 976) (Tap 220467 1 None 160 50) (Tap 276317 3 None 132 818) (Tap 235662 1 None 848 1021) (Tap 235653 1 None 848 1012) (Tap 235658 5 None 848 1017).
Definition lane5 := Lane
 (Tap 235681 32 None 848 1040) (Tap 235677 6 None 848 1036) (Tap 235698 6 None 848 1057) (Tap 235680 7 None 848 1039) (Tap 235696 7 None 848 1055) (Tap 235695 1 None 848 1054) (Tap 235679 1 None 848 1038) (Tap 235678 1 None 848 1037) (Tap 235683 6 None 848 1042) (Tap 235685 3 None 848 1044) (Tap 235684 1 None 848 1043) (Tap 235687 7 None 848 1046) (Tap 235689 32 None 848 1048) (Tap 220589 8 (Some 0) 117 561) (Tap 220590 1 None 120 259) (Tap 220491 6 None 156 979) (Tap 220494 1 None 160 53) (Tap 276255 3 None 132 822) (Tap 235697 1 None 848 1056) (Tap 235688 1 None 848 1047) (Tap 235693 5 None 848 1052).
Definition lane6 := Lane
 (Tap 235716 32 None 848 1075) (Tap 235712 6 None 848 1071) (Tap 235733 6 None 848 1092) (Tap 235715 7 None 848 1074) (Tap 235731 7 None 848 1090) (Tap 235730 1 None 848 1089) (Tap 235714 1 None 848 1073) (Tap 235713 1 None 848 1072) (Tap 235718 6 None 848 1077) (Tap 235720 3 None 848 1079) (Tap 235719 1 None 848 1078) (Tap 235722 7 None 848 1081) (Tap 235724 32 None 848 1083) (Tap 220593 8 (Some 0) 120 260) (Tap 220595 1 None 123 586) (Tap 220520 6 None 156 982) (Tap 220523 1 None 160 56) (Tap 276207 3 None 132 826) (Tap 235732 1 None 848 1091) (Tap 235723 1 None 848 1082) (Tap 235728 5 None 848 1087).
Definition lane7 := Lane
 (Tap 235751 32 None 848 1110) (Tap 235747 6 None 848 1106) (Tap 235768 6 None 848 1127) (Tap 235750 7 None 848 1109) (Tap 235766 7 None 848 1125) (Tap 235765 1 None 848 1124) (Tap 235749 1 None 848 1108) (Tap 235748 1 None 848 1107) (Tap 235753 6 None 848 1112) (Tap 235755 3 None 848 1114) (Tap 235754 1 None 848 1113) (Tap 235757 7 None 848 1116) (Tap 235759 32 None 848 1118) (Tap 220598 8 (Some 0) 123 587) (Tap 220599 1 None 129 42) (Tap 220549 6 None 156 985) (Tap 220552 1 None 160 59) (Tap 276150 3 None 132 830) (Tap 235767 1 None 848 1126) (Tap 235758 1 None 848 1117) (Tap 235763 5 None 848 1122).
Definition dispatch := [lane0;lane1;lane2;lane3;lane4;lane5;lane6;lane7].
Lemma checked : Forall (fun r => well (layout r)) dispatch.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
End MatchDispatch.
