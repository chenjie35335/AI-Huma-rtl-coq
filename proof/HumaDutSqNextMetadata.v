From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
Module SqNextRoutes.
Definition banks := [
 [Pin 57667 32 481; Pin 57668 32 482; Pin 57669 94 795; Pin 57670 32 483;
  Pin 57671 104 706; Pin 57672 33 0; Pin 57673 108 91; Pin 57674 33 1;
  Pin 57675 114 778; Pin 57676 33 2; Pin 57677 118 384; Pin 57678 33 3;
  Pin 57679 121 368; Pin 57680 33 4; Pin 57681 124 168; Pin 57683 33 5;
  Pin 57684 129 689; Pin 57685 33 6; Pin 57686 130 1121; Pin 57687 33 7;
  Pin 57688 133 384; Pin 57689 33 8; Pin 57690 156 66; Pin 57691 33 9;
  Pin 57692 157 121; Pin 57693 33 10; Pin 57694 160 231; Pin 57695 33 11;
  Pin 57696 161 354; Pin 57697 33 12; Pin 57698 162 282];
 [Pin 57701 34 0; Pin 57702 34 1; Pin 57703 94 796; Pin 57704 34 2;
  Pin 57705 104 707; Pin 57706 34 3; Pin 57707 108 92; Pin 57708 34 4;
  Pin 57709 114 779; Pin 57710 34 5; Pin 57711 118 385; Pin 57712 34 6;
  Pin 57713 121 369; Pin 57714 34 7; Pin 57715 124 169; Pin 57716 34 8;
  Pin 57718 129 690; Pin 57719 34 9; Pin 57720 130 1122; Pin 57721 34 10;
  Pin 57722 133 385; Pin 57723 34 11; Pin 57724 156 67; Pin 57725 34 12;
  Pin 57726 157 122; Pin 57727 35 0; Pin 57728 160 232; Pin 57729 35 1;
  Pin 57730 161 355; Pin 57731 35 2; Pin 57732 162 283];
 [Pin 57735 35 3; Pin 57736 35 4; Pin 57737 94 797; Pin 57738 35 5;
  Pin 57739 104 708; Pin 57740 35 6; Pin 57741 108 93; Pin 57742 35 7;
  Pin 57743 114 780; Pin 57744 35 8; Pin 57745 118 386; Pin 57746 35 9;
  Pin 57747 121 370; Pin 57748 35 10; Pin 57749 124 170; Pin 57750 35 11;
  Pin 57751 129 691; Pin 57753 35 12; Pin 57754 130 1123; Pin 57755 36 0;
  Pin 57756 133 386; Pin 57757 36 1; Pin 57758 156 68; Pin 57759 36 2;
  Pin 57760 157 123; Pin 57761 36 3; Pin 57762 160 233; Pin 57763 36 4;
  Pin 57764 161 356; Pin 57765 36 5; Pin 57766 162 284];
 [Pin 57769 36 6; Pin 57770 36 7; Pin 57771 94 798; Pin 57772 36 8;
  Pin 57773 104 709; Pin 57774 36 9; Pin 57775 108 94; Pin 57776 36 10;
  Pin 57777 114 781; Pin 57778 36 11; Pin 57779 118 387; Pin 57780 36 12;
  Pin 57781 121 371; Pin 57782 37 0; Pin 57783 124 171; Pin 57784 37 1;
  Pin 57785 129 692; Pin 57786 37 2; Pin 57788 130 1124; Pin 57789 37 3;
  Pin 57790 133 387; Pin 57791 37 4; Pin 57792 156 69; Pin 57793 37 5;
  Pin 57794 157 124; Pin 57795 37 6; Pin 57796 160 234; Pin 57797 37 7;
  Pin 57798 161 357; Pin 57799 37 8; Pin 57800 162 285];
 [Pin 57803 37 9; Pin 57804 37 10; Pin 57805 94 799; Pin 57806 37 11;
  Pin 57807 104 710; Pin 57808 37 12; Pin 57809 108 95; Pin 57810 38 0;
  Pin 57811 114 782; Pin 57812 38 1; Pin 57813 118 388; Pin 57814 38 2;
  Pin 57815 121 372; Pin 57816 38 3; Pin 57817 124 172; Pin 57818 38 4;
  Pin 57819 129 693; Pin 57820 38 5; Pin 57821 130 1125; Pin 57822 38 6;
  Pin 57823 133 388; Pin 57824 38 7; Pin 57825 156 70; Pin 57826 38 8;
  Pin 57827 157 125; Pin 57828 38 9; Pin 57829 160 235; Pin 57830 38 10;
  Pin 57831 161 358; Pin 57833 38 11; Pin 57834 162 286];
 [Pin 57836 38 12; Pin 57837 39 0; Pin 57838 94 800; Pin 57839 39 1;
  Pin 57840 104 711; Pin 57841 39 2; Pin 57842 108 96; Pin 57843 39 3;
  Pin 57844 114 783; Pin 57845 39 4; Pin 57846 118 389; Pin 57847 39 5;
  Pin 57848 121 373; Pin 57849 39 6; Pin 57850 124 173; Pin 57851 39 7;
  Pin 57852 129 694; Pin 57853 39 8; Pin 57854 130 1126; Pin 57855 39 9;
  Pin 57857 133 389; Pin 57858 39 10; Pin 57859 156 71; Pin 57860 39 11;
  Pin 57861 157 126; Pin 57862 39 12; Pin 57863 160 236; Pin 57864 40 0;
  Pin 57865 161 359; Pin 57866 40 1; Pin 57867 162 287];
 [Pin 57869 40 2; Pin 57870 40 3; Pin 57871 94 801; Pin 57872 40 4;
  Pin 57873 104 712; Pin 57874 40 5; Pin 57875 108 97; Pin 57876 40 6;
  Pin 57877 114 784; Pin 57878 40 7; Pin 57879 118 390; Pin 57881 40 8;
  Pin 57882 121 374; Pin 57883 40 9; Pin 57884 124 174; Pin 57885 40 10;
  Pin 57886 129 695; Pin 57887 40 11; Pin 57888 130 1127; Pin 57889 40 12;
  Pin 57890 133 390; Pin 57891 41 0; Pin 57892 156 72; Pin 57893 41 1;
  Pin 57894 157 127; Pin 57895 41 2; Pin 57896 160 237; Pin 57897 41 3;
  Pin 57898 161 360; Pin 57899 41 4; Pin 57900 162 288];
 [Pin 57903 41 5; Pin 57904 41 6; Pin 57906 94 802; Pin 57907 41 7;
  Pin 57908 104 713; Pin 57909 41 8; Pin 57910 108 98; Pin 57911 41 9;
  Pin 57912 114 785; Pin 57913 41 10; Pin 57914 118 391; Pin 57915 41 11;
  Pin 57916 121 375; Pin 57917 41 12; Pin 57918 124 175; Pin 57919 42 0;
  Pin 57920 129 696; Pin 57921 42 1; Pin 57922 130 1128; Pin 57923 42 2;
  Pin 57924 133 391; Pin 57925 42 3; Pin 57926 156 73; Pin 57927 42 4;
  Pin 57928 157 128; Pin 57929 42 5; Pin 57930 160 238; Pin 57931 42 6;
  Pin 57932 161 361; Pin 57933 42 7; Pin 57934 162 289]].
Definition slots := [
 [Pin 57936 163 383; Pin 57937 163 391; Pin 57938 190 14; Pin 57939 164 7;
  Pin 57940 190 926; Pin 57941 165 1; Pin 57942 193 218; Pin 57943 165 9;
  Pin 57944 195 277; Pin 57945 166 3; Pin 57946 196 769; Pin 57947 166 11;
  Pin 57948 198 10; Pin 57949 167 5; Pin 57950 217 42];
 [Pin 57952 163 384; Pin 57953 164 0; Pin 57954 190 15; Pin 57955 164 8;
  Pin 57956 190 927; Pin 57957 165 2; Pin 57958 193 219; Pin 57959 165 10;
  Pin 57960 195 278; Pin 57961 166 4; Pin 57962 196 770; Pin 57963 166 12;
  Pin 57964 198 11; Pin 57965 167 6; Pin 57966 217 43];
 [Pin 57969 163 385; Pin 57970 164 1; Pin 57971 190 16; Pin 57972 164 9;
  Pin 57973 190 928; Pin 57974 165 3; Pin 57975 193 220; Pin 57976 165 11;
  Pin 57977 195 279; Pin 57978 166 5; Pin 57979 196 771; Pin 57980 166 13;
  Pin 57981 198 12; Pin 57982 167 7; Pin 57983 217 44];
 [Pin 57985 163 386; Pin 57986 164 2; Pin 57987 190 17; Pin 57988 164 10;
  Pin 57989 190 929; Pin 57990 165 4; Pin 57991 193 221; Pin 57992 165 12;
  Pin 57993 195 280; Pin 57994 166 6; Pin 57995 196 772; Pin 57996 167 0;
  Pin 57997 198 13; Pin 57998 167 8; Pin 57999 217 45];
 [Pin 58001 163 387; Pin 58002 164 3; Pin 58003 190 18; Pin 58004 164 11;
  Pin 58005 190 930; Pin 58006 165 5; Pin 58007 193 222; Pin 58008 165 13;
  Pin 58009 195 281; Pin 58010 166 7; Pin 58011 196 773; Pin 58012 167 1;
  Pin 58013 198 14; Pin 58014 167 9; Pin 58015 217 46];
 [Pin 58017 163 388; Pin 58018 164 4; Pin 58019 190 19; Pin 58020 164 12;
  Pin 58021 190 931; Pin 58022 165 6; Pin 58023 193 223; Pin 58024 166 0;
  Pin 58025 195 282; Pin 58026 166 8; Pin 58027 196 774; Pin 58028 167 2;
  Pin 58029 198 15; Pin 58030 167 10; Pin 58031 217 47];
 [Pin 58033 163 389; Pin 58034 164 5; Pin 58035 190 20; Pin 58036 164 13;
  Pin 58037 190 932; Pin 58038 165 7; Pin 58039 193 224; Pin 58040 166 1;
  Pin 58041 195 283; Pin 58042 166 9; Pin 58043 196 775; Pin 58044 167 3;
  Pin 58045 198 16; Pin 58046 167 11; Pin 58047 217 48];
 [Pin 58049 163 390; Pin 58050 164 6; Pin 58051 190 21; Pin 58052 165 0;
  Pin 58053 190 933; Pin 58054 165 8; Pin 58055 193 225; Pin 58056 166 2;
  Pin 58057 195 284; Pin 58058 166 10; Pin 58059 196 776; Pin 58060 167 4;
  Pin 58061 198 17; Pin 58062 167 12; Pin 58063 217 49]].
Definition cache :=
 let b32 := bank 32 in
 let b33 := bank 33 in
 let b34 := bank 34 in
 let b35 := bank 35 in
 let b36 := bank 36 in
 let b37 := bank 37 in
 let b38 := bank 38 in
 let b39 := bank 39 in
 let b40 := bank 40 in
 let b41 := bank 41 in
 let b42 := bank 42 in
 let b94 := bank 94 in
 let b104 := bank 104 in
 let b108 := bank 108 in
 let b114 := bank 114 in
 let b118 := bank 118 in
 let b121 := bank 121 in
 let b124 := bank 124 in
 let b129 := bank 129 in
 let b130 := bank 130 in
 let b133 := bank 133 in
 let b156 := bank 156 in
 let b157 := bank 157 in
 let b160 := bank 160 in
 let b161 := bank 161 in
 let b162 := bank 162 in
 let b163 := bank 163 in
 let b164 := bank 164 in
 let b165 := bank 165 in
 let b166 := bank 166 in
 let b167 := bank 167 in
 let b190 := bank 190 in
 let b193 := bank 193 in
 let b195 := bank 195 in
 let b196 := bank 196 in
 let b198 := bank 198 in
 let b217 := bank 217 in
 fun p n => nth_error (
  if Z.of_nat p =? 32 then b32 else
  if Z.of_nat p =? 33 then b33 else
  if Z.of_nat p =? 34 then b34 else
  if Z.of_nat p =? 35 then b35 else
  if Z.of_nat p =? 36 then b36 else
  if Z.of_nat p =? 37 then b37 else
  if Z.of_nat p =? 38 then b38 else
  if Z.of_nat p =? 39 then b39 else
  if Z.of_nat p =? 40 then b40 else
  if Z.of_nat p =? 41 then b41 else
  if Z.of_nat p =? 42 then b42 else
  if Z.of_nat p =? 94 then b94 else
  if Z.of_nat p =? 104 then b104 else
  if Z.of_nat p =? 108 then b108 else
  if Z.of_nat p =? 114 then b114 else
  if Z.of_nat p =? 118 then b118 else
  if Z.of_nat p =? 121 then b121 else
  if Z.of_nat p =? 124 then b124 else
  if Z.of_nat p =? 129 then b129 else
  if Z.of_nat p =? 130 then b130 else
  if Z.of_nat p =? 133 then b133 else
  if Z.of_nat p =? 156 then b156 else
  if Z.of_nat p =? 157 then b157 else
  if Z.of_nat p =? 160 then b160 else
  if Z.of_nat p =? 161 then b161 else
  if Z.of_nat p =? 162 then b162 else
  if Z.of_nat p =? 163 then b163 else
  if Z.of_nat p =? 164 then b164 else
  if Z.of_nat p =? 165 then b165 else
  if Z.of_nat p =? 166 then b166 else
  if Z.of_nat p =? 167 then b167 else
  if Z.of_nat p =? 190 then b190 else
  if Z.of_nat p =? 193 then b193 else
  if Z.of_nat p =? 195 then b195 else
  if Z.of_nat p =? 196 then b196 else
  if Z.of_nat p =? 198 then b198 else
  if Z.of_nat p =? 217 then b217 else
  bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition dbl w e := join (w+w) w e e.
Definition stretch t :=
 let e := tap_expr 1 t in
 let x2 := dbl 1 e in let x4 := dbl 2 x2 in let x8 := dbl 4 x4 in
 let x16 := dbl 8 x8 in let x32 := dbl 16 x16 in let x64 := dbl 32 x32 in
 join 147 128 (join 19 16 (join 3 2 e x2) x16) (dbl 64 x64).
Definition rowpin (ps:list pin) n := nth (n+n) ps (Pin 0 0 0).
Definition masked (ps:list pin) n := nth (n+n-1) ps (Pin 0 0 0).
Fixpoint chain f ps data sel n :=
 route_eq f (masked ps n) 147 (VExprBinOp VBinBAnd (data n) (stretch (sel n))) /\
 match n with
 | O => True
 | S m => route_eq f (rowpin ps n) 147
    (VExprBinOp VBinBOr (ref (rowpin ps m)) (ref (masked ps n))) /\ chain f ps data sel m end.
Definition wires b := nth b banks [].
Definition mux i := nth i slots [].
Definition control b := nth b [57666;57700;57733;57767;57801;57835;57868;57902] 0.
Definition rowtap b l := Tap (control b) 16 (Some (Z.of_nat l)) 8 (997+b).
Definition coltap i b := Tap 260313 8 (Some (Z.of_nat ((b+8-i) mod 8))) 865 1254.
Definition raw b l := StqPack.expr (layout b l).
Definition top b := rowpin (wires b) 15.
Definition data b := ref (top b).
Definition spec f i := chain f (wires i) (raw i) (rowtap i) 15 /\
  chain f (mux i) data (coltap i) 7 /\ id (rowpin (mux i) 7) = Dest.row i.
Definition checks := fold_right (fun i P => spec cache i /\ P) True (seq 0 8).
End SqNextRoutes.
