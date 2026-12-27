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
Module MatchBank.
Import ReadBank.
Definition g0 := Bank [
  Tap 234237 32 None 847 915; Tap 234276 32 None 847 954; Tap 234287 32 None 847 965; Tap 234298 32 None 847 976; Tap 234309 32 None 847 987; Tap 234320 32 None 847 998; Tap 234331 32 None 847 1009; Tap 234342 32 None 847 1020]
 [
  Tap 234353 32 None 847 1031; Tap 234364 32 None 847 1042; Tap 234248 32 None 847 926; Tap 234259 32 None 847 937; Tap 234268 32 None 847 946; Tap 234269 32 None 847 947; Tap 234270 32 None 847 948; Tap 234271 32 None 847 949]
 [
  Tap 234272 32 None 847 950; Tap 234273 32 None 847 951; Tap 234274 32 None 847 952; Tap 234275 32 None 847 953; Tap 234277 32 None 847 955; Tap 234278 32 None 847 956; Tap 234279 32 None 847 957; Tap 234280 32 None 847 958]
 [
  Tap 234281 32 None 847 959; Tap 234282 32 None 847 960; Tap 234283 32 None 847 961; Tap 234284 32 None 847 962; Tap 234285 32 None 847 963; Tap 234286 32 None 847 964; Tap 234288 32 None 847 966; Tap 234289 32 None 847 967].
Lemma checked0 : ready g0.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition g1 := Bank [
  Tap 234290 32 None 847 968; Tap 234291 32 None 847 969; Tap 234292 32 None 847 970; Tap 234293 32 None 847 971; Tap 234294 32 None 847 972; Tap 234295 32 None 847 973; Tap 234296 32 None 847 974; Tap 234297 32 None 847 975]
 [
  Tap 234299 32 None 847 977; Tap 234300 32 None 847 978; Tap 234301 32 None 847 979; Tap 234302 32 None 847 980; Tap 234303 32 None 847 981; Tap 234304 32 None 847 982; Tap 234305 32 None 847 983; Tap 234306 32 None 847 984]
 [
  Tap 234307 32 None 847 985; Tap 234308 32 None 847 986; Tap 234310 32 None 847 988; Tap 234311 32 None 847 989; Tap 234312 32 None 847 990; Tap 234313 32 None 847 991; Tap 234314 32 None 847 992; Tap 234315 32 None 847 993]
 [
  Tap 234316 32 None 847 994; Tap 234317 32 None 847 995; Tap 234318 32 None 847 996; Tap 234319 32 None 847 997; Tap 234321 32 None 847 999; Tap 234322 32 None 847 1000; Tap 234323 32 None 847 1001; Tap 234324 32 None 847 1002].
Lemma checked1 : ready g1.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition g2 := Bank [
  Tap 234325 32 None 847 1003; Tap 234326 32 None 847 1004; Tap 234327 32 None 847 1005; Tap 234328 32 None 847 1006; Tap 234329 32 None 847 1007; Tap 234330 32 None 847 1008; Tap 234332 32 None 847 1010; Tap 234333 32 None 847 1011]
 [
  Tap 234334 32 None 847 1012; Tap 234335 32 None 847 1013; Tap 234336 32 None 847 1014; Tap 234337 32 None 847 1015; Tap 234338 32 None 847 1016; Tap 234339 32 None 847 1017; Tap 234340 32 None 847 1018; Tap 234341 32 None 847 1019]
 [
  Tap 234343 32 None 847 1021; Tap 234344 32 None 847 1022; Tap 234345 32 None 847 1023; Tap 234346 32 None 847 1024; Tap 234347 32 None 847 1025; Tap 234348 32 None 847 1026; Tap 234349 32 None 847 1027; Tap 234350 32 None 847 1028]
 [
  Tap 234351 32 None 847 1029; Tap 234352 32 None 847 1030; Tap 234354 32 None 847 1032; Tap 234355 32 None 847 1033; Tap 234356 32 None 847 1034; Tap 234357 32 None 847 1035; Tap 234358 32 None 847 1036; Tap 234359 32 None 847 1037].
Lemma checked2 : ready g2.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition g3 := Bank [
  Tap 234360 32 None 847 1038; Tap 234361 32 None 847 1039; Tap 234362 32 None 847 1040; Tap 234363 32 None 847 1041; Tap 234238 32 None 847 916; Tap 234239 32 None 847 917; Tap 234240 32 None 847 918; Tap 234241 32 None 847 919]
 [
  Tap 234242 32 None 847 920; Tap 234243 32 None 847 921; Tap 234244 32 None 847 922; Tap 234245 32 None 847 923; Tap 234246 32 None 847 924; Tap 234247 32 None 847 925; Tap 234249 32 None 847 927; Tap 234250 32 None 847 928]
 [
  Tap 234251 32 None 847 929; Tap 234252 32 None 847 930; Tap 234253 32 None 847 931; Tap 234254 32 None 847 932; Tap 234255 32 None 847 933; Tap 234256 32 None 847 934; Tap 234257 32 None 847 935; Tap 234258 32 None 847 936]
 [
  Tap 234260 32 None 847 938; Tap 234261 32 None 847 939; Tap 234262 32 None 847 940; Tap 234263 32 None 847 941; Tap 234264 32 None 847 942; Tap 234265 32 None 847 943; Tap 234266 32 None 847 944; Tap 234267 32 None 847 945].
Lemma checked3 : ready g3.
Proof. unfold ready,block. repeat match goal with |- _ /\ _ => split | |- Forall _ _ => apply taps_all end;
  vm_compute;repeat constructor;discriminate. Qed.
Definition vector := join 4096 2048 (join 2048 1024 (full g0) (full g1)) (join 2048 1024 (full g2) (full g3)).
Definition contents st := ((words st g0 ++ words st g1) ++ (words st g2 ++ words st g3))%list.
Lemma packed_vector d st (H:observed d st) : packed d st 32 4096 vector (contents st).
Proof.
  exact (branch d st 32 2048 _ _ _ _ ltac:(lia)
    (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked0) (packed_full d st H _ checked1))
    (branch d st 32 1024 _ _ _ _ ltac:(lia) (packed_full d st H _ checked2) (packed_full d st H _ checked3))).
Qed.
Lemma shift_bank d st (H:observed d st) id a v :
  0 <= a < 128 -> ev d st (low id 7) = value 7 (127-a) ->
  nth_error (contents st) (Z.to_nat a) = Some v ->
  ev d st (RV.resize 32 (VExprBinOp VBinShr vector (VExprBinOp VBinMul (low id 7) (RV.num 32)))) = value 32 v.
Proof.
  intros A Addr N.
  destruct (packed_vector d st H) as [_ [_ [z [P G]]]].
  destruct (G _ _ N) as [V T].
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits].
  unfold ev in P,Addr. rewrite P,Addr.
  change (Sret (HMapBits (szBAnd
     (Build_SZ ((Z.shiftr (z mod 2^4096) ((((127-a) mod 2^7) * 32) mod 2^32)) mod 2^32) 32 false)
     (Build_SZ (2^32-1) 32 false))) = value 32 v).
  rewrite (Z.mod_small (127-a) (2^7) ltac:(lia)), (Z.mod_small ((127-a)*32) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold value,bits. repeat f_equal. apply Z.bits_inj. intro j.
  destruct (Z_lt_ge_dec j 32) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [J|J].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by lia.
      rewrite <- (T j ltac:(lia)), Z2Nat.id by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End MatchBank.
