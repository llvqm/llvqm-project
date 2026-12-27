cmake_minimum_required(VERSION 3.21)
if(CMAKE_CURRENT_SOURCE_DIR STREQUAL CMAKE_CURRENT_BINARY_DIR)
  message(FATAL_ERROR "Use a separate build directory (-B out) to keep Makefile and build.ninja intact.")
endif()
project(LLVQMPair LANGUAGES NONE)
find_program(LLVQM llvqm)
find_program(QAR qar)
if(NOT LLVQM OR NOT QAR)
  message(FATAL_ERROR "Put the LLVQM bin directory containing llvqm and qar on PATH, or set -DLLVQM and -DQAR.")
endif()
find_package(Python3 COMPONENTS Interpreter REQUIRED)

set(src "${CMAKE_CURRENT_SOURCE_DIR}")
set(sources Prepare.llq Bell.llq Read.llq)
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS
             ${sources} members.txt)

# The compiler parses imports before any .oq files exist. For these simple
# basenames each -M line consists of "target: source [import.oq ...]".
execute_process(COMMAND "${LLVQM}" -M ${sources} WORKING_DIRECTORY "${src}"
                OUTPUT_VARIABLE rules OUTPUT_STRIP_TRAILING_WHITESPACE
                COMMAND_ERROR_IS_FATAL ANY)
string(REPLACE "\n" ";" rules "${rules}")
foreach(rule IN LISTS rules)
  separate_arguments(inputs UNIX_COMMAND "${rule}")
  list(POP_FRONT inputs target source)
  string(REGEX REPLACE ":$" "" obj "${target}")
  add_custom_command(OUTPUT ${obj}
    COMMAND "${LLVQM}" -c -MD -MF ${obj}.d -I . "${src}/${source}" -o ${obj}
    DEPENDS "${src}/${source}" ${inputs}
    DEPFILE ${obj}.d VERBATIM)
endforeach()

file(STRINGS members.txt members)
add_custom_command(OUTPUT libpair.aq
  COMMAND Python3::Interpreter "${src}/graph.py" archive libpair.aq "${QAR}"
  DEPENDS graph.py members.txt ${members} VERBATIM)

add_custom_command(OUTPUT bell
  COMMAND "${LLVQM}" "@${src}/link.rsp" Bell.oq -L . -lpair -MD -MF bell.d -o bell
  DEPENDS link.rsp Bell.oq libpair.aq DEPFILE bell.d VERBATIM)
add_custom_command(OUTPUT read
  COMMAND "${LLVQM}" "@${src}/link.rsp" Read.oq --entry outputPair -MD -MF read.d -o read
  DEPENDS link.rsp Read.oq DEPFILE read.d VERBATIM)
add_custom_target(examples ALL DEPENDS bell read)
