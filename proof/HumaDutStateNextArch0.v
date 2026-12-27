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
From Huma Require Import HumaDutReadZero HumaDutPrfPort.
Import Bus ReadZero PrfPort.
Module StateNextArch0.
Definition ports := [
  Port (L 256545 863 463) (L 173900 15 127) (L 173901 15 128) (L 173902 64 79) (L 173903 64 80)
       (L 173904 102 77) (L 173905 106 182) (L 173906 110 479) (L 364060 0 1738) (L 364061 0 1739);
  Port (L 256556 863 474) (L 173927 15 129) (L 173928 15 130) (L 173929 64 81) (L 173930 64 82)
       (L 173931 102 78) (L 173932 106 183) (L 173933 110 480) (L 364062 0 1740) (L 364063 0 1741);
  Port (L 256560 863 478) (L 173953 15 131) (L 173954 15 132) (L 173955 64 83) (L 173956 65 0)
       (L 173957 102 79) (L 173958 106 184) (L 173959 110 481) (L 364064 0 1742) (L 364065 0 1743);
  Port (L 256561 863 479) (L 173980 15 133) (L 173981 15 134) (L 173982 65 1) (L 173983 65 2)
       (L 173984 102 80) (L 173985 106 185) (L 173986 110 482) (L 364066 0 1744) (L 364067 0 1745);
  Port (L 256562 863 480) (L 174007 15 135) (L 174008 15 136) (L 174009 65 3) (L 174010 65 4)
       (L 174011 102 81) (L 174012 106 186) (L 174014 110 483) (L 364068 0 1746) (L 364069 0 1747);
  Port (L 256563 863 481) (L 174034 15 137) (L 174035 15 138) (L 174036 65 5) (L 174037 65 6)
       (L 174038 102 82) (L 174040 106 187) (L 174041 110 484) (L 364070 0 1748) (L 364071 0 1749);
  Port (L 256564 863 482) (L 174061 15 139) (L 174062 15 140) (L 174063 65 7) (L 174064 65 8)
       (L 174065 102 83) (L 174066 106 188) (L 174067 110 485) (L 364072 0 1750) (L 364073 0 1751);
  Port (L 256565 863 483) (L 174088 15 141) (L 174089 15 142) (L 174090 65 9) (L 174093 65 10)
       (L 174094 102 84) (L 174095 106 189) (L 174096 110 486) (L 364074 0 1752) (L 364075 0 1753)].
Lemma checked : Forall (fun p => atwidth (tag p) 7 /\ wired p) ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextArch0.
