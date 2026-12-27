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
Module StateNextArch1.
Definition ports := [
  Port (L 256566 863 484) (L 174114 15 143) (L 174115 15 144) (L 174117 65 11) (L 174118 65 12)
       (L 174119 102 85) (L 174120 106 190) (L 174121 110 487) (L 364076 0 1754) (L 364077 0 1755);
  Port (L 256535 863 453) (L 174140 15 145) (L 174142 15 146) (L 174143 65 13) (L 174144 65 14)
       (L 174145 102 86) (L 174146 106 191) (L 174147 110 488) (L 364078 0 1756) (L 364079 0 1757);
  Port (L 256536 863 454) (L 174166 15 147) (L 174168 15 148) (L 174169 65 15) (L 174170 65 16)
       (L 174171 102 87) (L 174172 106 192) (L 174173 110 489) (L 364080 0 1758) (L 364081 0 1759);
  Port (L 256537 863 455) (L 174193 15 149) (L 174194 15 150) (L 174195 65 17) (L 174196 65 18)
       (L 174197 102 88) (L 174198 106 193) (L 174199 110 490) (L 364082 0 1760) (L 364083 0 1761);
  Port (L 256538 863 456) (L 174219 15 151) (L 174220 15 152) (L 174221 65 19) (L 174222 65 20)
       (L 174223 102 89) (L 174224 106 194) (L 174225 110 491) (L 364084 0 1762) (L 364085 0 1763);
  Port (L 256539 863 457) (L 174245 15 153) (L 174246 15 154) (L 174247 65 21) (L 174248 65 22)
       (L 174249 102 90) (L 174250 106 195) (L 174251 110 492) (L 364086 0 1764) (L 364087 0 1765);
  Port (L 256540 863 458) (L 174271 15 155) (L 174272 15 156) (L 174273 65 23) (L 174274 65 24)
       (L 174275 102 91) (L 174276 106 196) (L 174277 110 493) (L 364088 0 1766) (L 364089 0 1767);
  Port (L 256541 863 459) (L 174298 15 157) (L 174299 15 158) (L 174300 65 25) (L 174301 65 26)
       (L 174302 102 92) (L 174303 106 197) (L 174304 110 494) (L 364090 0 1768) (L 364091 0 1769)].
Lemma checked : Forall (fun p => atwidth (tag p) 7 /\ wired p) ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextArch1.
