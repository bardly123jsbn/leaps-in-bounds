import LeapsInBounds.Proofs.Ramsey68.Core

/-!
# Ramsey68.Graph — Explicit 135-Vertex Ramsey Witness for `R(6, 8) >= 136`

Encodes the explicit 135-vertex `(6, 8)`-Ramsey graph `ramsey-6-8-lower-136.g6`
(SHA-256 `7cbc0afd632985c906e66601d2729ca18a8b1bce6f025f585ece129dbba13f23`)
under the explicit blue-degeneracy vertex relabeling `v ↦ perm[v]`:
`perm = [77, 122, 8, 14, 15, 113, 131, 109, 25, 62, 93, 48, 29, 78, 107, 121, 45, 97, 13, 127, 64, 95, 81, 44, 58, 39, 34, 67, 98, 20, 21, 100, 76, 99, 79, 43, 57, 12, 92, 104, 112, 91, 68, 129, 72, 35, 51, 73, 82, 30, 60, 11, 116, 6, 56, 42, 28, 119, 17, 37, 130, 4, 24, 0, 106, 3, 23, 88, 120, 18, 9, 96, 87, 31, 54, 2, 1, 105, 22, 38, 114, 71, 7, 26, 47, 94, 126, 63, 59, 125, 80, 16, 84, 61, 134, 85, 86, 55, 111, 41, 110, 65, 46, 40, 118, 117, 10, 74, 90, 108, 124, 32, 49, 27, 115, 128, 36, 5, 101, 69, 50, 75, 70, 102, 33, 53, 133, 123, 66, 89, 52, 83, 19, 132, 103]`
as 3×45-bit block-aligned adjacency tables `rowR3` and `rowB3` with O(log 45) depth-6
binary lookup trees, and proves irreflexivity, symmetry, and complement consistency
purely inside the Lean 4 kernel (`by rfl`). Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1024

namespace LeapsInBounds.Proofs.Ramsey68

private def rowR3_0 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0x3ed49d8230,0x463a16e9f8,0x637a827390d⟩ ⟨0x28b56326ca2,0x14f5ef8a0882,0x18a71113d545⟩) (Bool.casesOn (Nat.ble b 41) ⟨0x15a7267034,0x373c70a3f70,0xa4ddc802a59⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x81f1459d706,0x1f87d1462a16,0x7984c682b07⟩ ⟨0xa9c95a1bc3,0x7a68db3764,0x1388a16a3ac3⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0x9240aab0931,0x152cf8881554,0x1d75452c959a⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x12a3f019c3,0x1740f3b0e5bb,0xddc41261a25⟩ ⟨0x11843be0a238,0x1697ea271236,0x508e8837e64⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0x16421a371132,0xaa2772d3d70,0x682f05819e6⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x1b009141e5bf,0x119fe91284b,0x28dfc2072be⟩ ⟨0x16a12ad71081,0x1ff190b790b,0x58c6b0d624a⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x1a500bd64946,0x85d8e46c536,0x8d1ce97c8e⟩ ⟨0xf044594291a,0x3eccaf9ec15,0x64074630e4e⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x1548170b870a,0x8f4f2486bec,0x9d442cf2e28⟩ (Bool.casesOn (Nat.ble b 29) ⟨0x19010a643e48,0x1d901ff20be8,0xe0c647f4c8d⟩ ⟨0x46401744e85,0xb977b2038bd,0x13c19ae914c9⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0x1a3883395956,0xcf53e6fc221,0x13417c340651⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x1b64230758f,0x96c842d2ba9,0xd17a8eb2ab2⟩ ⟨0x1e0180a36604,0x76a5c2655ac,0x5c2aee2163f⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0xcf6d844b081,0x1b0bc0fcc46,0x2d24de71a21⟩ (Bool.casesOn (Nat.ble b 23) ⟨0x56bb00a5c4c,0xe09dba2236,0x443683db9ee⟩ ⟨0x10e704223230,0x9d963d5678e,0x3050e3d12f6⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x36e6208643c,0x6f237425d15,0x7cd32423794⟩ ⟨0xcf07c839481,0x6c7ea610f23,0xa5c2f6024ad⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x1b573804970a,0x7ee7bb5259,0x14a9e66500a⟩ (Bool.casesOn (Nat.ble b 18) ⟨0x13809141612d,0x1111f6990889,0x1aaffd30f6ae⟩ ⟨0x141762110912,0xc89fcf20dce,0x1159880ba6fb⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0xd9685a0430e,0xfb618bbdfdb,0x892444b8e0⟩ (Bool.casesOn (Nat.ble b 15) ⟨0x129c942c0cc1,0x4bc8d996775,0x78e0a9381e7⟩ ⟨0x122882301174,0xee53e67d2a1,0x1b536f2cc651⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0xe0a3d4a08f1,0xfd0a124c749,0xf13ec43f90b⟩ (Bool.casesOn (Nat.ble b 12) ⟨0xc294ec80532,0x61407f16972,0x5d3def4b163⟩ ⟨0x7545bb08089,0x4d2d5d4f2cc,0xc81b4a4a6dd⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x9c37105408d,0xf2e4e4dd3ba,0x6c4c41732d3⟩ (Bool.casesOn (Nat.ble b 9) ⟨0xa08ed712000,0xae4751f049a,0x77c95f528f8⟩ ⟨0x1320e4920089,0x1babe7fe1877,0x19856c960893⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0x3db981ea038,0xd322960e8af,0x115cb5a12975⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x94c2a215a1c,0x84659d3f443,0xe7fdcb0d37⟩ ⟨0x1425101c001,0xd2f4ec5d33a,0x1ef6c61bf3c3⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0x1cb800c8e105,0x1ce229753618,0x10dfdbd6ca9c⟩ (Bool.casesOn (Nat.ble b 3) ⟨0x14b910c4e187,0xce3297d3698,0x18fdc8ce0e8c⟩ ⟨0x29c95a1b83,0x12726853a764,0xbb8b272bfc3⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x60a3d4a88b1,0xdd9a1a447c9,0x1721ef5b381b⟩ (Bool.casesOn (Nat.ble b 0) ⟨0xb5b98162018,0x1d3a296878af,0x94ca6b1ed75⟩ ⟨0x1cc2a295a7c,0x1a4f5953e443,0x8f5ecc38837⟩))))))

private def rowR3_1 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0xae04008022b,0x490088b980,0x14b2130c5514⟩ ⟨0x212f886cff7,0x1905b472352,0x54531e24268⟩) (Bool.casesOn (Nat.ble b 41) ⟨0xae05467f976,0x12d0377b27,0x5eb86070888⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x6712462ee09,0x4900809082,0x193a02bcc944⟩ ⟨0x6cd6e8a4b46,0x802bc955ae9,0x74e4aa01ac4⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0xa35f3e7d634,0x821ab58c10d,0x4a0dc6269e0⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x1d479df0d4bd,0x120c29664860,0x7cd06020aea⟩ ⟨0xd959f538f7a,0x820705342f,0x44f2c475681⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0xd2ef2db710e,0xc005321c6fc,0x2ae3cb3014a⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x18f0c950a47,0x124083839fae,0x1eb07a8cc0a0⟩ ⟨0x1aa7b833acc1,0x4012750bdd,0xe947d13b45⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x173424721bfb,0x520244b42fe,0x6d5d269202c⟩ ⟨0xe2e30ac8255,0x128014b8e2a0,0x86c037a7c13⟩) (Bool.casesOn (Nat.ble b 30) ⟨0xeeb8b3d5204,0x5882a110e77,0x53584c6a60e⟩ (Bool.casesOn (Nat.ble b 29) ⟨0xff9a4bc1ec9,0xc1016456c10,0x10aef133aa8⟩ ⟨0x19f8b2fcc73e,0x1c284511f8a,0x7e02499194b⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0x12dcf74e9481,0xd1540f30c2c,0x445a8445f46⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x19af772789fb,0x9c081034830,0x118aa6e412ad⟩ ⟨0xc1a5f5dbe40,0x1236072c311,0x1b56c8116ec⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0x1c7bf0f8aa40,0x8bcc002616b,0xe49e6c04686⟩ (Bool.casesOn (Nat.ble b 23) ⟨0xe5461d177b7,0x8f8081c0b74,0x116ee4059427⟩ ⟨0x9c9419f32c4,0x130910048290,0x9cbbb694950⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x303d0e4bbfb,0x8c67400de25,0x40f48c4317b⟩ ⟨0x717d36e336,0x4551400005f,0x38468464bff⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x1149419f36b9,0x585b5044773,0x10f9aa694a40⟩ (Bool.casesOn (Nat.ble b 18) ⟨0xd959b1b0e12,0x10830100b4a7,0x145f3757d291⟩ ⟨0x12321e80de74,0xd6441900c67,0x2d8e0a737c8⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0x1f2657568689,0xc4a1e002703,0x359d4be0c66⟩ (Bool.casesOn (Nat.ble b 15) ⟨0x13d1abbacf9,0xd3ef8000554,0x55554241c9a⟩ ⟨0x10431202d9c9,0x129904c81091,0x177288d96da0⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0x104796d3f9c7,0x5d34e500051,0x770aac529a0⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x175da98131bb,0x1c21420a0b03,0x178108f719dd⟩ ⟨0x5b424529af2,0x172820488056,0x16c5d379a52c⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x1e1dea6e2302,0x154cf9442231,0xac1250f70b2⟩ (Bool.casesOn (Nat.ble b 9) ⟨0x5d306e744bd,0x38f05f0039,0x132960e76057⟩ ⟨0x720d9b3d87c,0xd1fa5d22918,0x25808c75236⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0x15d6cce7684c,0x1c8c27132205,0x9f6e020ba1b⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x1840ec8e9d16,0x131f20888000,0x1c2bc69727b6⟩ ⟨0x1598c217728d,0x95683355006,0x769424a31fd⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0x1572fd21ab4a,0x57b9b5c0c00,0x5bdc8690052⟩ (Bool.casesOn (Nat.ble b 3) ⟨0x16f321532e70,0x816cdb1de00,0x6a721a62a31⟩ ⟨0x104cec9e5d76,0x1be32200600,0x499c5af66b7⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x3a3a7c5130a,0x4be916d1141,0x27580a15abf⟩ (Bool.casesOn (Nat.ble b 0) ⟨0xa6e03a62fc3,0xe2aa23e3040,0x6ee2c45227b⟩ ⟨0x4d387bc387,0x5a4867eed04,0x22ff1a61068⟩))))))

private def rowR3_2 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0x980300c8374,0x12080918b480,0x101250c710⟩ ⟨0xcc0c828d25b,0x20902800980,0x22111ad118⟩) (Bool.casesOn (Nat.ble b 41) ⟨0x12f54d417c44,0x1deab249f0fa,0x92082186b⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x171972e9cc4c,0x15a2226fe57,0x481654ae3⟩ ⟨0x3e4bcd5e70e,0xf40eda3e560,0x1404d62d5⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0xb5ea64b3af9,0x14de2cb4393a,0x44e246ca⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x4c1b774adf3,0xd67339fdb46,0x28a22196⟩ ⟨0x1880000804dd,0x169da510c5f7,0x80213084390⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0x12c08a24e579,0x120a841fc32c,0x100033188500⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x76e407f053a,0x7754bde06eb,0x40048809aa9⟩ ⟨0x1ccec8e90ff3,0x97395691137,0x2008c162a4c⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x18100f19e0e0,0x173049c88193,0x8200b1846d0⟩ ⟨0x1c8a39cef2b5,0xc6696db3cfd,0x500042102a1⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x15382c1c7dff,0x482db96d1ad,0x20404c43b62⟩ (Bool.casesOn (Nat.ble b 29) ⟨0x6fdd308eaf5,0x18e476715e9,0x1880025282e⟩ ⟨0x113d5d6ad38f,0x8387fbc4d13,0x4500281a20f⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0xc1b305835a8,0x189a008b1001,0x183001098d38⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x162e3fbde2b5,0x1b854f0e222,0x4e00623c83⟩ ⟨0x68b56baffc7,0x4f4ef0b088a,0x8580039955⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0x4a4f1a06e,0x174f4a9850c0,0x1032201c4500⟩ (Bool.casesOn (Nat.ble b 23) ⟨0x9c4022885a4,0x180540881819,0xa321018845a⟩ ⟨0x422ae0137b3,0xb1cae46e69d,0x4c8a01408cf⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x313ee7264bd,0x8a79af8f662,0x13808805120c⟩ ⟨0x13cb7fb8b50a,0xb930897353d,0x2c148026129⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x81051892e6e,0x215600ab080,0x18160380c434⟩ (Bool.casesOn (Nat.ble b 18) ⟨0x396e98480d4,0x120b20929868,0x93213009100⟩ ⟨0x10c4d392be30,0x1628996f6e9b,0x304c2c0308b⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0x1961ce554afd,0xcf1c02e2ed9,0xcc40c203064⟩ (Bool.casesOn (Nat.ble b 15) ⟨0x1827eb854dc7,0x436659cfeae,0x3017440082c⟩ ⟨0x880010ff06b,0x20881081100,0x181835180550⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0x82e4018c062,0x1aa912b88e0c,0x1ba202300511⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x172e896e7d4e,0x87c044ddda,0x144e82604c5⟩ ⟨0x19fa27da684c,0x11257d4d2b45,0xc088c4e006d⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x1773cb0247bf,0x7c570b3e114,0x60cdc810091⟩ (Bool.casesOn (Nat.ble b 9) ⟨0x8a3f46c909a,0x102197079088,0x10921b10e032⟩ ⟨0x76d9ecc9878,0x964de3c039e,0x13afa0400021⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0x1a90014161ca,0x129430e4f0c0,0x18709628c012⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x19a69ef1e78,0x5e84e2de8cc,0x3eb08842806⟩ ⟨0xd353187bd4a,0xbd434f62463,0x7868582b004⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0x788faf2583,0x8ca4d62dadf,0x609d0331602⟩ (Bool.casesOn (Nat.ble b 3) ⟨0x4881cc49fa7,0x100100e92ffe,0x19621510cd00⟩ ⟨0x148fe53c5434,0xc52ec653147,0xc8c71e51000⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x1a7b45e911b3,0x13069f2236cc,0x14464d330c0⟩ (Bool.casesOn (Nat.ble b 0) ⟨0x39f0d9d6acd,0x51b3630fae,0x6c0e98405a0⟩ ⟨0x1f407625fbcf,0x252968255e,0x7092ca47a00⟩))))))

private def rowB3_0 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0xfc12b627dcf,0x1fb9c5e91607,0x19c857d8c6f2⟩ ⟨0x1574a9cd935d,0xb0a1075f77d,0x758eeec2aba⟩) (Bool.casesOn (Nat.ble b 41) ⟨0x1bea58d98fcb,0x1c8c38f5c08f,0x15b2237fd5a6⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x15e0eba628f9,0x782eb9d5e9,0x1867b397d4f8⟩ ⟨0x1e5636a5e43c,0x1f859724c89b,0xc775e95c53c⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0x165bf554f6ce,0xad30777eaab,0x28abad36a65⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x1fad5c0fe63c,0x8bf0c4f1a44,0x1223bed9e5da⟩ ⟨0xe5bc41f5dc7,0x96815d8edc9,0x1af7177c819b⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0x9ade5c8eecd,0x155d88d2c28f,0x197d0fa7e619⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x4f76ebe1a40,0x1ee6016ed7b4,0x1d7203df8d41⟩ ⟨0x95ad528ef7e,0x1e00e6f486f4,0x1a7394f29db5⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x5adf429b6b9,0x17a271b93ac9,0x1f72e3168371⟩ ⟨0x10faba6bd6e5,0x1c13350613ea,0x19bf8b9cf1b1⟩) (Bool.casesOn (Nat.ble b 30) ⟨0xab768f478f5,0x170b0db79413,0x162bbd30d1d7⟩ (Bool.casesOn (Nat.ble b 29) ⟨0x6feb59bc1b7,0x26fe00df417,0x11f39b80b372⟩ ⟨0x1b9bde8bb17a,0x146884dfc742,0xc3e6516eb36⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0x5c76cc6a6a9,0x130ac1903dde,0xcbe83cbf9ae⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x1e49b5cf8a70,0x16937bd2d456,0x12e85714d54d⟩ ⟨0x1fe7b5c99fb,0x1895a3d9aa53,0x1a3d511de9c0⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0x130925bb4f7e,0x1e4f43f033b9,0x1d2db218e5de⟩ (Bool.casesOn (Nat.ble b 23) ⟨0x1a944ef5a3b3,0x1f1f6245ddc9,0x1bbc97c24611⟩ ⟨0xf18fb5dcdcf,0x16269c2a9871,0x1cfaf1c2ed09⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x1c919db79bc3,0x190dc8bda2ea,0x1832cdbdc86b⟩ ⟨0x130f835c6b7e,0x1938159ef0dc,0x15a3d09fdb52⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x4a8c7eb68f5,0x1f811844ada6,0x1eb56199aff5⟩ (Bool.casesOn (Nat.ble b 18) ⟨0xc7f6eb69ed2,0xeee0966f776,0x55002cf0951⟩ ⟨0xbe89deaf6ed,0x1376030df231,0xea677f45904⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0x12697a5dbcf1,0x1049e7442024,0x1f76dbbb471f⟩ (Bool.casesOn (Nat.ble b 15) ⟨0xd636bd2f33e,0x1b437266988a,0x1871f56c7e18⟩ ⟨0xdd77dcf6e8b,0x111ac1982d5e,0x4ac90d339ae⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0x11f5c2b5b70e,0x102f5edb38b6,0x10ec13bc06f4⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x13d6b137dacd,0x19ebf80e968d,0x1a2c210b4e9c⟩ ⟨0x18aba44f6f76,0x1b2d2a2b0d33,0x137e4b5b5922⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x163c8efab772,0x10d1b1b22c45,0x193b3be8cd2c⟩ (Bool.casesOn (Nat.ble b 9) ⟨0x15f7128edbff,0x151b8ae0fb65,0x18836a0ad707⟩ ⟨0xcdf1b6dfd76,0x4541801e788,0x67a9369f76c⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0x1c2467e15ec7,0x12cdd69f1750,0xea34a5ed68a⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x16b3d5dea563,0x17b9a62c0bbc,0x1f180234f2c8⟩ ⟨0x1ebdaefe3fbe,0x12d0b13a2cc5,0x10939e40c3c⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0x347ff371eda,0x31dd68ac9e7,0xf2024293563⟩ (Bool.casesOn (Nat.ble b 3) ⟨0xb46ef3b1e68,0x131cd682c967,0x7023731f173⟩ ⟨0x1fd636a5e474,0xd8d97ac589b,0x14474d8d403c⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x19f5c2b5774a,0x12265e5bb836,0x8de10a4c7e4⟩ (Bool.casesOn (Nat.ble b 0) ⟨0x14a467e9dfe5,0x2c5d6978750,0x16b3594e128a⟩ ⟨0x1e33d5d6a582,0x5b0a6ac1bbc,0x170a133c77c8⟩))))))

private def rowB3_1 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0x151fbff7fdd4,0xfb6ff77467f,0xb4decf3aaeb⟩ ⟨0x1ded07793008,0x166fa4b8dcad,0x1abace1dbd97⟩) (Bool.casesOn (Nat.ble b 41) ⟨0x151fab980689,0x1bed2fc884d8,0x1a1479f8f777⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x198edb9d11f6,0x1db6ff7f6f7d,0x6c5fd4336bb⟩ ⟨0x19329175b4b9,0x16fd436aa516,0x18b1b55fe53b⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0x15ca0c1829cb,0x175e54a73ef2,0x1b5f239d961f⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x2b8620f2b42,0xdb3d699b79f,0x1832f9fdf515⟩ ⟨0x126a60ac7085,0x1f5df8facbd0,0x1bb0d3b8a97e⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0x12d10d248ef1,0x13efacde3903,0x1d51c34cfeb5⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x1e70f36af5b8,0xdb77c7c6051,0x14f85733f5f⟩ ⟨0x55847cc533e,0x1fbbed8af422,0x1f16b82ec4ba⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x8cbdb8de404,0x1adddbb4bd01,0x192a2d96dfd3⟩ ⟨0x11d1cf537daa,0xd7eeb471d5f,0x1793fc8583ec⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x111474c2adfb,0x1a7755eef188,0x1aca7b3959f1⟩ (Bool.casesOn (Nat.ble b 29) ⟨0x10065b43e136,0x13efa9ba93ef,0x1ef510ecc557⟩ ⟨0x6074d0338c1,0x1e3d5baee075,0x181fdb66e6b4⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0xd2308b16b7e,0x12eaaf0cf3d3,0x1bba57bba0b9⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x65088d87604,0x163f76fcb7cf,0xe75591bed52⟩ ⟨0x13e5a0a241bf,0x1edc9b8d3cee,0x1e4a937ee913⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0x3840f0755bf,0x17433dfd9e94,0x11b6193fb979⟩ (Bool.casesOn (Nat.ble b 23) ⟨0x11ab9e2e8848,0x1707f6e3f48b,0xe911bfa6bd8⟩ ⟨0x1636be60cd3b,0xcf6ef7b7d6f,0x16344496b6af⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x1cfc2f1b4404,0x17398bbf21da,0x1bf0b73bce84⟩ ⟨0x1f8e82c91cc9,0x1baaebdfffa0,0x1c7b97b9b400⟩) (Bool.casesOn (Nat.ble b 19) ⟨0xeb6be60c946,0x1a7a4aebb88c,0xf065596b5bf⟩ (Bool.casesOn (Nat.ble b 18) ⟨0x126a64e4f1ed,0xf7cfef74b58,0xba0c8a82d6e⟩ ⟨0xdcde17f218b,0x129bbe6bf398,0x1d271f58c837⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0xd9a8a97976,0x13b5e1fdd8fc,0x1ca62b41f399⟩ (Bool.casesOn (Nat.ble b 15) ⟨0x1ec2e5445306,0x12c107fefaab,0x1aaaabdbe365⟩ ⟨0xfbcedfd2636,0xd66fb376f6e,0x88d7726925f⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0xfb8692c0638,0x1a2cb1afbfae,0x188f553ad65f⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x8a2567ece44,0x3debdf5d4fc,0x87ef708e622⟩ ⟨0x1a4bdbad650d,0x8d7dfb76fa9,0x93a2c865ad3⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x1e21591dcfd,0xab306bbd5ce,0x153edaf08f4d⟩ (Bool.casesOn (Nat.ble b 9) ⟨0x1a2cf918bb42,0x1fc70fa0fbc6,0xcd69f189fa8⟩ ⟨0x18df264c2783,0x12e05a2dd4e7,0x1da7f738adc9⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0xa29331897b3,0x373d8ecdcfa,0x16091fdf45e4⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x7bf137162e9,0xce0df777f7f,0x3d43968d849⟩ ⟨0xa673de88d72,0x16a97ccaafb9,0x1896bdb5ce02⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0xa8d02de54b5,0x1a8464a3f3df,0x1a423796ffad⟩ (Bool.casesOn (Nat.ble b 3) ⟨0x90cdeacd18f,0x17e9324e21ef,0x1958de59d5ce⟩ ⟨0xfb31361a289,0x1e41cddff9f7,0x1b663a509948⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x1c5c583aecf5,0x1b416e92eeba,0x1d8a7f5ea540⟩ (Bool.casesOn (Nat.ble b 0) ⟨0x1591fc59d03c,0x11d55dc1cfbd,0x1911d3badd84⟩ ⟨0x1fb2c7843c78,0x1a5b798112fa,0x1dd00e59ef97⟩))))))

private def rowB3_2 (b : Nat) : M3 :=
  (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 42) (Bool.casesOn (Nat.ble b 43) ⟨0x167fcff37c8b,0xdf7f6e74b7f,0xfefedaf38ef⟩ ⟨0x133f37d72da4,0x1df6fd7ff67f,0x17ddeee52ee7⟩) (Bool.casesOn (Nat.ble b 41) ⟨0xd0ab2be83bb,0x2154db60f05,0x1bf6df7de794⟩ (Bool.casesOn (Nat.ble b 40) ⟨0x8e68d1633b3,0x1ea5ddd901a8,0x1dfb7e9ab51c⟩ ⟨0x1c1b432a18f1,0x10bf125c1a9f,0x1efebfb29d2a⟩))) (Bool.casesOn (Nat.ble b 36) (Bool.casesOn (Nat.ble b 38) ⟨0x14a159b4c506,0xb21d34bc6c5,0x1f7fbb1db935⟩ (Bool.casesOn (Nat.ble b 37) ⟨0x1b3e488b520c,0x1298cc6024b9,0x1fbfd75dde69⟩ ⟨0x77ffff7fb22,0x9625aef3a08,0x17ddecf7bc6f⟩)) (Bool.casesOn (Nat.ble b 35) ⟨0xd3f75db1a86,0xdf57be03cd3,0xfefcce77aff⟩ (Bool.casesOn (Nat.ble b 34) ⟨0x1891bf80fac5,0x188ab421f914,0x1bf7b77f6556⟩ ⟨0x3313716f00c,0x168c6a96eec8,0x1dfb73e9d5b3⟩)))) (Bool.casesOn (Nat.ble b 28) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x7eff0e61f1f,0x8cfb6377e6c,0x17ddf4e7b92f⟩ ⟨0x375c6310d4a,0x13996924c302,0x1afefbdefd5e⟩) (Bool.casesOn (Nat.ble b 30) ⟨0xac7d3e38200,0x1b7d24692e52,0x1dfb7b3bc49d⟩ (Bool.casesOn (Nat.ble b 29) ⟨0x19022cf7150a,0x1e71b898ea16,0x1e77bfdad7d1⟩ ⟨0xec2a2952c70,0x17c78043b2ec,0x1bafdd7e5df0⟩))) (Bool.casesOn (Nat.ble b 25) (Bool.casesOn (Nat.ble b 27) ⟨0x13e4cfa7ca57,0x765ff74effe,0x7cfeef672c7⟩ (Bool.casesOn (Nat.ble b 26) ⟨0x9d1c0421d4a,0x1e47ab0f1ddd,0x1fb1f79dc37c⟩ ⟨0x1974a9450038,0x1b0b10f4f775,0x1f7a7bfc66aa⟩)) (Bool.casesOn (Nat.ble b 24) ⟨0x1ffb5b0e5f91,0x8b0b567af3f,0xfcddde3baff⟩ (Bool.casesOn (Nat.ble b 23) ⟨0x163bfdd77a5b,0x7fabf77e7e6,0x15cdeee77ba5⟩ ⟨0x1bdd51fec84c,0x14e351b91962,0x1b375f6bf730⟩))))) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 17) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x1cec118d9b42,0x17586507099d,0xc7f77baedf3⟩ ⟨0xc3480474af5,0x146cf768cac2,0x1d3eb7dd9ed6⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x17efae76d191,0x1dea9ff54f7f,0x7e9fc6f3bcb⟩ (Bool.casesOn (Nat.ble b 18) ⟨0x1c69167b7f2b,0xdf4df6d6797,0x16cdecf76eff⟩ ⟨0xf3b2c6d41cf,0x9d766909164,0x1cfb3d3bcf74⟩))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 16) ⟨0x69e31aab502,0x130e3fd1d126,0x133bf3ddcf9b⟩ (Bool.casesOn (Nat.ble b 15) ⟨0x7d8147ab238,0x1bc99a630151,0x1cfe8bbef7d3⟩ ⟨0x177ffef00f94,0x1df77ef7eeff,0x7e7cae77aaf⟩)) (Bool.casesOn (Nat.ble b 13) ⟨0x17d1bfe73f9d,0x556ed4771f3,0x45dfdcfbaee⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x8d1769182b1,0x1f783fbb2225,0x1ebb17d9db3a⟩ ⟨0x605d82597b3,0xeda82b2d4ba,0x13f773b1ef92⟩)))) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 8) (Bool.casesOn (Nat.ble b 10) ⟨0x88c34fdb840,0x183a8f4c1eeb,0x19f3237ef76e⟩ (Bool.casesOn (Nat.ble b 9) ⟨0x175c0b936f65,0xfde68f86f77,0xf6de4ef1bcd⟩ ⟨0x189261336787,0x169b21c3fc61,0xc505fbffdde⟩)) (Bool.casesOn (Nat.ble b 7) ⟨0x56ffebe9e35,0xd6bcf1b0f3f,0x78f69d73eed⟩ (Bool.casesOn (Nat.ble b 6) ⟨0x1e659610e187,0x1a17b1d21733,0x1c14f77bd779⟩ ⟨0x12cace7842b5,0x142bcb09db9c,0x18797a7d4fbb⟩))) (Bool.casesOn (Nat.ble b 2) (Bool.casesOn (Nat.ble b 4) ⟨0x1f877050da7c,0x1735b29d2520,0x19f62fcce9dd⟩ (Bool.casesOn (Nat.ble b 3) ⟨0x1b77e33b6058,0xffeff16d001,0x69deaef32ef⟩ ⟨0xb701ac3abcb,0x13ad139aceb8,0x13738e1aeff7⟩)) (Bool.casesOn (Nat.ble b 1) ⟨0x584ba16ee4c,0xcf960ddc933,0x1ebb9b2ccf3b⟩ (Bool.casesOn (Nat.ble b 0) ⟨0x1c60f2629532,0x1fae4c9cf051,0x193f167bfa5d⟩ ⟨0xbf89da0430,0x1fdad697daa1,0x18f6d35b85fe⟩))))))

def rowR3 (blk b : Nat) : M3 :=
  match blk with
  | 0 => rowR3_0 b
  | 1 => rowR3_1 b
  | 2 => rowR3_2 b
  | _ => ⟨0, 0, 0⟩

def rowB3 (blk b : Nat) : M3 :=
  match blk with
  | 0 => rowB3_0 b
  | 1 => rowB3_1 b
  | 2 => rowB3_2 b
  | _ => ⟨0, 0, 0⟩

def adj135 (u v : Fin 135) : Bool :=
  (rowR3 (u.val / 45) (u.val % 45)).testBit v.val

/-! ### Pure-Kernel Graph Property Checkers (`by rfl`) -/

private def m3Eq (a b : M3) : Bool :=
  (a.b0 == b.b0) && (a.b1 == b.b1) && (a.b2 == b.b2)

private theorem eq_of_m3Eq (a b : M3) (h : m3Eq a b = true) : a = b := by
  cases a; cases b
  unfold m3Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  subst h0 h1 h2; rfl

private def compM3 (blk b : Nat) (r : M3) : M3 :=
  match blk with
  | 0 => ⟨Nat.xor (Nat.xor mask45 (Nat.shiftLeft 1 b)) r.b0, Nat.xor mask45 r.b1, Nat.xor mask45 r.b2⟩
  | 1 => ⟨Nat.xor mask45 r.b0, Nat.xor (Nat.xor mask45 (Nat.shiftLeft 1 b)) r.b1, Nat.xor mask45 r.b2⟩
  | _ => ⟨Nat.xor mask45 r.b0, Nat.xor mask45 r.b1, Nat.xor (Nat.xor mask45 (Nat.shiftLeft 1 b)) r.b2⟩

private def checkIrr3 : Nat → Bool
  | 0 => true
  | u + 1 => !((rowR3 (u / 45) (u % 45)).testBit u) && checkIrr3 u

private def checkSymmRow3 (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => ((rowR3 (u / 45) (u % 45)).testBit v == (rowR3 (v / 45) (v % 45)).testBit u) && checkSymmRow3 u v

private def checkSymmAll3 : Nat → Bool
  | 0 => true
  | u + 1 => checkSymmRow3 u 135 && checkSymmAll3 u

private def checkComp3 : Nat → Bool
  | 0 => true
  | u + 1 => m3Eq (rowB3 (u / 45) (u % 45)) (compM3 (u / 45) (u % 45) (rowR3 (u / 45) (u % 45))) && checkComp3 u

private theorem ok_irr3 : checkIrr3 135 = true := by rfl
private theorem ok_symm3 : checkSymmAll3 135 = true := by rfl
private theorem ok_comp3 : checkComp3 135 = true := by rfl

private theorem checkIrr3_sound : ∀ m, checkIrr3 m = true → ∀ u, u < m → (rowR3 (u / 45) (u % 45)).testBit u = false
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | m + 1, h, u, hu => by
    simp only [checkIrr3, Bool.and_eq_true, Bool.not_eq_true'] at h
    if heq : u = m then subst heq; exact h.1
    else exact checkIrr3_sound m h.2 u (by omega)

private theorem checkSymmRow3_sound (u : Nat) : ∀ m, checkSymmRow3 u m = true →
    ∀ v, v < m → (rowR3 (u / 45) (u % 45)).testBit v = (rowR3 (v / 45) (v % 45)).testBit u
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | m + 1, h, v, hv => by
    simp only [checkSymmRow3, Bool.and_eq_true] at h
    if heq : v = m then subst heq; exact eq_of_beq h.1
    else exact checkSymmRow3_sound u m h.2 v (by omega)

private theorem checkSymmAll3_sound : ∀ m, checkSymmAll3 m = true →
    ∀ u, u < m → ∀ v, v < 135 → (rowR3 (u / 45) (u % 45)).testBit v = (rowR3 (v / 45) (v % 45)).testBit u
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | m + 1, h, u, hu => by
    simp only [checkSymmAll3, Bool.and_eq_true] at h
    if heq : u = m then subst heq; exact checkSymmRow3_sound u 135 h.1
    else exact checkSymmAll3_sound m h.2 u (by omega)

private theorem checkComp3_sound : ∀ m, checkComp3 m = true →
    ∀ u, u < m → rowB3 (u / 45) (u % 45) = compM3 (u / 45) (u % 45) (rowR3 (u / 45) (u % 45))
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | m + 1, h, u, hu => by
    simp only [checkComp3, Bool.and_eq_true] at h
    if heq : u = m then subst heq; exact eq_of_m3Eq _ _ h.1
    else exact checkComp3_sound m h.2 u (by omega)

theorem rowR3_irr (u : Nat) (hu : u < 135) : (rowR3 (u / 45) (u % 45)).testBit u = false :=
  checkIrr3_sound 135 ok_irr3 u hu

theorem rowR3_symm (u w : Nat) (hu : u < 135) (hw : w < 135) :
    (rowR3 (u / 45) (u % 45)).testBit w = (rowR3 (w / 45) (w % 45)).testBit u :=
  checkSymmAll3_sound 135 ok_symm3 u hu w hw

private theorem compM3_testBit (a b w : Nat) (r : M3)
    (ha : a < 3) (hb : b < 45) (hirr : r.testBit (45 * a + b) = false) :
    (compM3 a b r).testBit w = if w < 135 ∧ 45 * a + b ≠ w then !r.testBit w else false := by
  have hmlt : w % 45 < 45 := Nat.mod_lt w (by omega)
  have hself : ∀ (x : Nat) (k : Nat), k < 45 →
      (Nat.xor (Nat.xor mask45 (Nat.shiftLeft 1 b)) x).testBit k =
      (if k = b then x.testBit k else !x.testBit k) := by
    intro x k hk
    change ((mask45 ^^^ Nat.shiftLeft 1 b) ^^^ x).testBit k = _
    rw [Nat.testBit_xor, Nat.testBit_xor, mask45_testBit, testBit_one_shl]
    simp only [hk, decide_true]
    by_cases hkb : k = b <;> simp [hkb]
  have hother : ∀ (x : Nat) (k : Nat), k < 45 →
      (Nat.xor mask45 x).testBit k = !x.testBit k := by
    intro x k hk
    change (mask45 ^^^ x).testBit k = _
    rw [Nat.testBit_xor, mask45_testBit]; simp [hk]
  unfold M3.testBit at hirr ⊢
  have hd_ab : (45 * a + b) / 45 = a := by omega
  have hr_ab : (45 * a + b) % 45 = b := by omega
  rw [hd_ab, hr_ab] at hirr
  if hw0 : w / 45 = 0 then
    have hw : w < 135 := by omega
    rw [hw0]
    match a with
    | 0 =>
      simp only [compM3] at hirr ⊢
      rw [hself r.b0 (w % 45) hmlt]
      if hwb : w % 45 = b then
        rw [ite_eq_left_of_eq_true _ _ (eq_true hwb),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
        exact hirr
      else
        rw [ite_eq_right_of_eq_false _ _ (eq_false hwb),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
    | 1 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b0 (w % 45) hmlt
    | 2 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b0 (w % 45) hmlt
    | _ + 3 => omega
  else if hw1 : w / 45 = 1 then
    have hw : w < 135 := by omega
    rw [hw1]
    match a with
    | 0 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b1 (w % 45) hmlt
    | 1 =>
      simp only [compM3] at hirr ⊢
      rw [hself r.b1 (w % 45) hmlt]
      if hwb : w % 45 = b then
        rw [ite_eq_left_of_eq_true _ _ (eq_true hwb),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
        exact hirr
      else
        rw [ite_eq_right_of_eq_false _ _ (eq_false hwb),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
    | 2 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b1 (w % 45) hmlt
    | _ + 3 => omega
  else if hw2 : w / 45 = 2 then
    have hw : w < 135 := by omega
    rw [hw2]
    match a with
    | 0 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b2 (w % 45) hmlt
    | 1 =>
      simp only [compM3]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      exact hother r.b2 (w % 45) hmlt
    | 2 =>
      simp only [compM3] at hirr ⊢
      rw [hself r.b2 (w % 45) hmlt]
      if hwb : w % 45 = b then
        rw [ite_eq_left_of_eq_true _ _ (eq_true hwb),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
        exact hirr
      else
        rw [ite_eq_right_of_eq_false _ _ (eq_false hwb),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
    | _ + 3 => omega
  else
    have hnw : ¬ (w < 135) := by omega
    simp only [hnw, false_and, ite_false]

theorem rowB3_testBit (a b w : Nat) (ha : a < 3) (hb : b < 45) :
    (rowB3 a b).testBit w = if w < 135 ∧ 45 * a + b ≠ w then !(rowR3 a b).testBit w else false := by
  let u := 45 * a + b
  have hu : u < 135 := by omega
  have hd : u / 45 = a := by omega
  have hr : u % 45 = b := by omega
  have hcomp := checkComp3_sound 135 ok_comp3 u hu
  have hirr := rowR3_irr u hu
  rw [hd, hr] at hcomp hirr
  rw [hcomp]
  exact compM3_testBit a b w (rowR3 a b) ha hb hirr

theorem rowB3_symm (u w : Nat) (hu : u < 135) (hw : w < 135) :
    (rowB3 (u / 45) (u % 45)).testBit w = (rowB3 (w / 45) (w % 45)).testBit u := by
  rw [rowB3_testBit (u / 45) (u % 45) w (by omega) (Nat.mod_lt u (by omega)),
      rowB3_testBit (w / 45) (w % 45) u (by omega) (Nat.mod_lt w (by omega)),
      show 45 * (u / 45) + u % 45 = u by omega,
      show 45 * (w / 45) + w % 45 = w by omega]
  if huw : u = w then
    subst huw; simp
  else
    have hwu : w ≠ u := Ne.symm huw
    simp [hu, hw, huw, hwu, rowR3_symm u w hu hw]

theorem rowB3_nonAdj (a b w : Nat) (ha : a < 3) (hb : b < 45) (h : (rowB3 a b).testBit w = true) :
    45 * a + b ≠ w ∧ (rowR3 a b).testBit w = false := by
  rw [rowB3_testBit a b w ha hb] at h
  split at h
  · next hc => exact ⟨hc.2, by simpa using h⟩
  · cases h

theorem rowR3_nonAdj (a b w : Nat) (ha : a < 3) (hb : b < 45) (h : (rowR3 a b).testBit w = true) :
    45 * a + b ≠ w ∧ (rowB3 a b).testBit w = false := by
  have hw : w < 135 := M3.testBit_lt135 _ w h
  have hne : 45 * a + b ≠ w := by
    intro heq
    have hirr := rowR3_irr (45 * a + b) (by omega)
    rw [show (45 * a + b) / 45 = a by omega, show (45 * a + b) % 45 = b by omega, heq] at hirr
    rw [hirr] at h; cases h
  refine ⟨hne, ?_⟩
  rw [rowB3_testBit a b w ha hb]
  simp [hw, hne, h]

/-! ### Per-Vertex Checkers (`checkVertexR`, `checkVertexB`) -/

def checkVertexR (v : Nat) : Bool :=
  checkAuto3 rowR3 rowB3 5 (M3.land (gtMask3 v) (rowR3 (v / 45) (v % 45)))

def checkVertexB (v : Nat) : Bool :=
  checkAuto3 rowB3 rowR3 7 (M3.land (gtMask3 v) (rowB3 (v / 45) (v % 45)))

theorem okR (v : Nat) (h : checkVertexR v = true) :
    NoCliqueM3 rowR3 5 (M3.land (gtMask3 v) (rowR3 (v / 45) (v % 45))) :=
  checkAuto3_sound rowR3 rowB3 rowB3_nonAdj rowR3_symm 5 _
    (M3.land_bounded_left _ _ (gtMask3_bounded v)) h

theorem okB (v : Nat) (h : checkVertexB v = true) :
    NoCliqueM3 rowB3 7 (M3.land (gtMask3 v) (rowB3 (v / 45) (v % 45))) :=
  checkAuto3_sound rowB3 rowR3 rowR3_nonAdj rowB3_symm 7 _
    (M3.land_bounded_left _ _ (gtMask3_bounded v)) h

end LeapsInBounds.Proofs.Ramsey68
