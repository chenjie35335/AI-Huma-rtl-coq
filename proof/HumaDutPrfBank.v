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

From Huma Require Import HumaDutReadBank.
Module PrfBank.
Import Bus Pack Select ReadBank.
(* Yosys packs physical register zero at the most significant end.
   Every bank quarter is the same 32-entry tree used for architectural reads. *)
Definition group0 := Bank
  [Tap 255826 32 None 862%nat 1094%nat; Tap 255865 32 None 862%nat 1133%nat; Tap 255876 32 None 862%nat 1144%nat; Tap 255887 32 None 862%nat 1155%nat; Tap 255898 32 None 862%nat 1166%nat; Tap 255909 32 None 862%nat 1177%nat; Tap 255920 32 None 862%nat 1188%nat; Tap 255931 32 None 862%nat 1199%nat]
  [Tap 255942 32 None 862%nat 1210%nat; Tap 255953 32 None 862%nat 1221%nat; Tap 255837 32 None 862%nat 1105%nat; Tap 255848 32 None 862%nat 1116%nat; Tap 255857 32 None 862%nat 1125%nat; Tap 255858 32 None 862%nat 1126%nat; Tap 255859 32 None 862%nat 1127%nat; Tap 255860 32 None 862%nat 1128%nat]
  [Tap 255861 32 None 862%nat 1129%nat; Tap 255862 32 None 862%nat 1130%nat; Tap 255863 32 None 862%nat 1131%nat; Tap 255864 32 None 862%nat 1132%nat; Tap 255866 32 None 862%nat 1134%nat; Tap 255867 32 None 862%nat 1135%nat; Tap 255868 32 None 862%nat 1136%nat; Tap 255869 32 None 862%nat 1137%nat]
  [Tap 255870 32 None 862%nat 1138%nat; Tap 255871 32 None 862%nat 1139%nat; Tap 255872 32 None 862%nat 1140%nat; Tap 255873 32 None 862%nat 1141%nat; Tap 255874 32 None 862%nat 1142%nat; Tap 255875 32 None 862%nat 1143%nat; Tap 255877 32 None 862%nat 1145%nat; Tap 255878 32 None 862%nat 1146%nat].
Lemma checked0 : ready group0.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition group1 := Bank
  [Tap 255879 32 None 862%nat 1147%nat; Tap 255880 32 None 862%nat 1148%nat; Tap 255881 32 None 862%nat 1149%nat; Tap 255882 32 None 862%nat 1150%nat; Tap 255883 32 None 862%nat 1151%nat; Tap 255884 32 None 862%nat 1152%nat; Tap 255885 32 None 862%nat 1153%nat; Tap 255886 32 None 862%nat 1154%nat]
  [Tap 255888 32 None 862%nat 1156%nat; Tap 255889 32 None 862%nat 1157%nat; Tap 255890 32 None 862%nat 1158%nat; Tap 255891 32 None 862%nat 1159%nat; Tap 255892 32 None 862%nat 1160%nat; Tap 255893 32 None 862%nat 1161%nat; Tap 255894 32 None 862%nat 1162%nat; Tap 255895 32 None 862%nat 1163%nat]
  [Tap 255896 32 None 862%nat 1164%nat; Tap 255897 32 None 862%nat 1165%nat; Tap 255899 32 None 862%nat 1167%nat; Tap 255900 32 None 862%nat 1168%nat; Tap 255901 32 None 862%nat 1169%nat; Tap 255902 32 None 862%nat 1170%nat; Tap 255903 32 None 862%nat 1171%nat; Tap 255904 32 None 862%nat 1172%nat]
  [Tap 255905 32 None 862%nat 1173%nat; Tap 255906 32 None 862%nat 1174%nat; Tap 255907 32 None 862%nat 1175%nat; Tap 255908 32 None 862%nat 1176%nat; Tap 255910 32 None 862%nat 1178%nat; Tap 255911 32 None 862%nat 1179%nat; Tap 255912 32 None 862%nat 1180%nat; Tap 255913 32 None 862%nat 1181%nat].
Lemma checked1 : ready group1.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition group2 := Bank
  [Tap 255914 32 None 862%nat 1182%nat; Tap 255915 32 None 862%nat 1183%nat; Tap 255916 32 None 862%nat 1184%nat; Tap 255917 32 None 862%nat 1185%nat; Tap 255918 32 None 862%nat 1186%nat; Tap 255919 32 None 862%nat 1187%nat; Tap 255921 32 None 862%nat 1189%nat; Tap 255922 32 None 862%nat 1190%nat]
  [Tap 255923 32 None 862%nat 1191%nat; Tap 255924 32 None 862%nat 1192%nat; Tap 255925 32 None 862%nat 1193%nat; Tap 255926 32 None 862%nat 1194%nat; Tap 255927 32 None 862%nat 1195%nat; Tap 255928 32 None 862%nat 1196%nat; Tap 255929 32 None 862%nat 1197%nat; Tap 255930 32 None 862%nat 1198%nat]
  [Tap 255932 32 None 862%nat 1200%nat; Tap 255933 32 None 862%nat 1201%nat; Tap 255934 32 None 862%nat 1202%nat; Tap 255935 32 None 862%nat 1203%nat; Tap 255936 32 None 862%nat 1204%nat; Tap 255937 32 None 862%nat 1205%nat; Tap 255938 32 None 862%nat 1206%nat; Tap 255939 32 None 862%nat 1207%nat]
  [Tap 255940 32 None 862%nat 1208%nat; Tap 255941 32 None 862%nat 1209%nat; Tap 255943 32 None 862%nat 1211%nat; Tap 255944 32 None 862%nat 1212%nat; Tap 255945 32 None 862%nat 1213%nat; Tap 255946 32 None 862%nat 1214%nat; Tap 255947 32 None 862%nat 1215%nat; Tap 255948 32 None 862%nat 1216%nat].
Lemma checked2 : ready group2.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition group3 := Bank
  [Tap 255949 32 None 862%nat 1217%nat; Tap 255950 32 None 862%nat 1218%nat; Tap 255951 32 None 862%nat 1219%nat; Tap 255952 32 None 862%nat 1220%nat; Tap 255827 32 None 862%nat 1095%nat; Tap 255828 32 None 862%nat 1096%nat; Tap 255829 32 None 862%nat 1097%nat; Tap 255830 32 None 862%nat 1098%nat]
  [Tap 255831 32 None 862%nat 1099%nat; Tap 255832 32 None 862%nat 1100%nat; Tap 255833 32 None 862%nat 1101%nat; Tap 255834 32 None 862%nat 1102%nat; Tap 255835 32 None 862%nat 1103%nat; Tap 255836 32 None 862%nat 1104%nat; Tap 255838 32 None 862%nat 1106%nat; Tap 255839 32 None 862%nat 1107%nat]
  [Tap 255840 32 None 862%nat 1108%nat; Tap 255841 32 None 862%nat 1109%nat; Tap 255842 32 None 862%nat 1110%nat; Tap 255843 32 None 862%nat 1111%nat; Tap 255844 32 None 862%nat 1112%nat; Tap 255845 32 None 862%nat 1113%nat; Tap 255846 32 None 862%nat 1114%nat; Tap 255847 32 None 862%nat 1115%nat]
  [Tap 255849 32 None 862%nat 1117%nat; Tap 255850 32 None 862%nat 1118%nat; Tap 255851 32 None 862%nat 1119%nat; Tap 255852 32 None 862%nat 1120%nat; Tap 255853 32 None 862%nat 1121%nat; Tap 255854 32 None 862%nat 1122%nat; Tap 255855 32 None 862%nat 1123%nat; Tap 255856 32 None 862%nat 1124%nat].
Lemma checked3 : ready group3.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition vector := join 4096 2048
  (join 2048 1024 (full group0) (full group1))
  (join 2048 1024 (full group2) (full group3)).
Definition contents st :=
  ((words st group0 ++ words st group1) ++ (words st group2 ++ words st group3))%list.
Definition read st a := nth (Z.to_nat a) (contents st) 0.
Definition architectural st a := if a =? 0 then 0 else read st a.
Definition shift k :=
  VExprBinOp VBinShr vector (VExprBinOp VBinMul (low k 7) (RV.num 32)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma packed_vector : packed d st 32 4096 vector (contents st).
Proof.
  pose proof (branch d st 32 1024 _ _ _ _ ltac:(lia)
    (packed_full d st H _ checked0) (packed_full d st H _ checked1)) as A.
  pose proof (branch d st 32 1024 _ _ _ _ ltac:(lia)
    (packed_full d st H _ checked2) (packed_full d st H _ checked3)) as B.
  exact (branch d st 32 2048 _ _ _ _ ltac:(lia) A B).
Qed.
Lemma access k a :
  0 <= a < 128 -> ev d st (low k 7) = value 7 (127-a) ->
  0 <= read st a < 2^32 /\
  ev d st (RV.resize 32 (shift k)) = value 32 (read st a).
Proof.
  intros A Addr.
  destruct packed_vector as [_ [L [z [P G]]]].
  assert (N : nth_error (contents st) (Z.to_nat a) = Some (read st a)).
  { apply nth_error_nth'. lia. }
  destruct (G _ _ N) as [V T]. split;[exact V|].
  unfold ev,RV.resize,RV.cast,shift. cbn [evalExpr sfbits].
  unfold ev in P,Addr. rewrite P,Addr.
  change (Sret (HMapBits (szBAnd
     (Build_SZ ((Z.shiftr (z mod 2^4096) ((((127-a) mod 2^7) * 32) mod 2^32)) mod 2^32) 32 false)
     (Build_SZ (2^32-1) 32 false))) = value 32 (read st a)).
  rewrite (Z.mod_small (127-a) (2^7) ltac:(lia)), (Z.mod_small ((127-a)*32) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold value,bits. repeat f_equal. apply Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 32) as [J|J].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [I|I].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by lia.
      rewrite <- (T j ltac:(lia)), Z2Nat.id by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Run.
End PrfBank.
